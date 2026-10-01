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
        "pub extern u64: * Type;\n\
         extern exit: function (host: Ref Host, status: u64);\n\
         pub pow2: Nat = 18446744073709551616;\n\
         g: 0 Type;\n\
         x = \"text\";\n",
    );
}

#[test]
fn module_pattern() {
    snap(
        "module_pattern",
        "(Ptr, pub Heap, size = vec_size) = std.memory;\n\
         (pub read = rd) = std.memory;\n\
         vec = std.vec;\n",
    );
}

#[test]
fn marks() {
    snap(
        "marks",
        "a = 0 Type;\nb = 1 Vec(u64);\nc = * type { Unit };\nd = 0 (low: Nat, high: Nat);\ne = 1 Ref T;\nf = * Self;\ng = 1 function (x: u64) -> u64;\n",
    );
}

#[test]
fn numbers_that_are_no_marks() {
    snap("numbers", "a = 0;\nb = 1 + x;\nc = (low = 1, high = 0);\n");
}

#[test]
fn prefixes() {
    snap(
        "prefixes",
        "a = ref buf.rows[0];\nb = mut buf;\nc = const f(x) + y;\nd = ref const table();\ne = mut const x;\n",
    );
}

#[test]
fn tuple_type() {
    snap(
        "tuple_type",
        "Range = (low: u64, high: u64,);\nSized = (n: Nat = 4, items: Array(u64, n));\n",
    );
}

#[test]
fn tuple_value() {
    snap(
        "tuple_value",
        "a = (x, y);\nb = (low = a, high = b,);\nc = (value = 3);\nd = ((a, b), c);\n",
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
fn function_without_a_value() {
    snap(
        "function_no_value",
        "report = function (host: Ref Host) { puts(ref host, text = \"done\"); };\n\
         start = function begin () { begin(); };\n\
         one = function () -> u64 { 1 };\n",
    );
}

#[test]
fn function_types() {
    snap(
        "function_types",
        "Unary = function (a: u64) -> u64;\nAction = function (host: Ref Host);\nThunk = function ();\nMake = function () -> u64;\n",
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
        "Nat = 0 type Nat { Zero, Succ(n: Self) };\nf = function outer (n: Nat) -> Nat { self(n) };\ng = function () -> u64 { loop rows (i: u64 = 0) { rows(i = i + 1) } };\n",
    );
}

#[test]
fn type_def() {
    snap(
        "type_def",
        "Option = type (T: * Type) {\n    pub None,\n    pub Some(value: T),\n};\n\
         Eq = 0 type (T: Type, a: T, b: T) { Refl: Self(T, a, a) };\n\
         Empty = type { };\n",
    );
}

#[test]
fn constructors_by_dot() {
    snap(
        "constructors",
        "a = .None;\nb = Option.Some(value = 3);\nc = .Some(value = .None);\n",
    );
}

#[test]
fn blocks() {
    snap(
        "blocks",
        "a = { 2 };\nb = { t = x + 1; t - 1 };\nc = { f(x); };\nd = { };\ne = lower + { upper - lower } / 2;\n",
    );
}

#[test]
fn a_block_of_one_expression_keeps_no_node_but_as_a_body() {
    snap(
        "bodies",
        "f = function () -> u64 { x };\ng = function (a) { a };\nh = match v { _ { 0 } };\n",
    );
}

#[test]
fn match_form() {
    snap(
        "match",
        "x = match ref cell {\n    .Some(value = p) { p.deref }\n    .Cons(_, _) as whole { first(whole) }\n    (a, b as c) { c }\n    .Yes() { 1 }\n    other { 0 }\n};\ny = match absurd { };\n",
    );
}

#[test]
fn bindings() {
    snap(
        "bindings",
        "f = function (p: (x: u64, y: u64)) {\n    (x, y) = p;\n    n: u64 = 0;\n    w: Mut Vec(T, items) -> Vec(T, .Nil) = mut v;\n    .Yes(_) = x < n else { .No(_) { n } };\n    (get, set = put) = std.vec;\n    mut buf[i] = buf[i] + 1;\n    mut v.buf[v.len].x = item;\n    f(x);\n};\n",
    );
}

#[test]
fn lists_and_arrays() {
    snap(
        "lists",
        "a = [];\nb = [2, 3, 5,];\nc = [0; 4];\nd = [[u64; 4]; 4];\ne = grid[0][3];\n",
    );
}

#[test]
fn loop_form() {
    snap(
        "loop",
        "a = function () -> u64 {\n    loop (i: u64 = 0, total = 0, seen, host: Ref Host) { self(i = i + 1) }\n};\nb = function () { loop () unbounded { self() } };\n",
    );
}

#[test]
fn operators() {
    snap(
        "operators",
        "a = x + y - z / 2;\nb = a < b + 1;\nc = f(x) == g(y);\n",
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
fn calls() {
    snap(
        "calls",
        "a = f(x, n = 4, buf = mut b.deref,);\nb = f();\nc = s.below(shorter(t)).x;\n",
    );
}

#[test]
fn lend_types() {
    snap(
        "lend_types",
        "a = Ref Const Str;\nb = Const Ref T;\nc = 0 Ref Str;\nd = Mut Vec(T) -> Vec(T);\ne = Mut buf.deref;\nf = function (x: Mut T, y: Ref x[0]) -> Mut Const T;\n",
    );
}

#[test]
fn deref_steps() {
    snap(
        "deref",
        "a = p.deref;\nb = q.deref.items[0];\nc = Ref f(x).deref;\nd = p.deref.deref.val;\n",
    );
}

#[test]
fn writes() {
    snap(
        "writes",
        "f = function () {\n    mut x = 1;\n    mut buf.rows[i].deref.count = g(mut buf, n = 1);\n    mut x;\n    x\n};\n",
    );
}

#[test]
fn tuple_type_of_one() {
    snap(
        "tuple_type_of_one",
        "a = (x: T);\nb = (x: T = d,);\nc = (x = e);\n",
    );
}

#[test]
fn tracked() {
    snap(
        "tracked",
        "a = tracked Type;\n\
         Entry = tracked type { Entry(at: Ref(u64), held: Access(at, 0)) };\n\
         pub extern open_heap: tracked function (host: Host) -> (host, heap: Heap);\n\
         f = function (made: tracked Option(Access(at, value)), nodes: tracked List(Entry)) { };\n",
    );
}

#[test]
fn ref_and_deref_steps() {
    snap(
        "ref_steps",
        "a = x.ref;\nb = point.x.ref;\nc = buffer[i].ref;\nd = p.deref.ref;\ne = table.ref[i];\n\
         f = function (at: Ref(u64), old: Ref u64) {\n    mut at.deref = old.deref;\n    r = ref at;\n    swap(a = first.ref, b = second.ref);\n};\n",
    );
}

#[test]
fn const_before_a_type() {
    snap(
        "const_types",
        "max = function (T: * Type, ord: const Ord(T), a: T, b: T) -> T { a };\n\
         pub extern checker_heap: function () -> const Heap;\n\
         table = const crc_table(poly = 79764919);\n",
    );
}

#[test]
fn results() {
    snap(
        "results",
        "main = function (host: Host) -> (host) { puts(text = \"hello\"); };\n\
         show = function (at: Ref(u64), value: 0 u64, read: Access(at, value, part = _))\n    -> (copy: u64, same: Eq(copy, value), read) {\n    (copy = at.deref)\n};\n\
         both: function (a: A, b: B) -> (a, b);\n\
         one: function () -> (x: T);\n",
    );
}

#[test]
fn patterns_of_one_entry() {
    snap(
        "patterns_of_one_entry",
        "(Ref) = std.memory;\n(pub read = rd) = std.memory;\n\
         f = function () {\n    (got) = vec.get(vector, index = mid);\n    (got = found) = vec.get(vector, index = mid);\n    .Some(value = (at = cell)) = alloc(T = u64).made else { .None { } };\n    (a, b) as pair = split(x);\n};\n",
    );
}

#[test]
fn operators_of_the_seven_levels() {
    snap(
        "operators_of_the_seven_levels",
        "a = x * y / z % w;\nb = x + y * z - w;\nc = x << n + 1 >> m;\nd = x & y << 2;\ne = x ^ y & z;\nf = x | y ^ z;\ng = x | y < z;\nh = x & mask == 0;\n",
    );
}

#[test]
fn marks_numbers_and_the_product() {
    snap(
        "marks_numbers_and_the_product",
        "a = 0 * 1;\nb = 1 * n;\nc = * T;\nd = f(* T, 0 U, 1 * n, 1);\nx: * Type;\ne = 1 T * 0 U;\n",
    );
}

#[test]
fn negative_literals() {
    snap(
        "negative_literals",
        "a = -1;\nb = x - 1;\nc = x -1;\nd = x - -1;\ne = f(-1, low = -128);\ng = [-1, 0, 1];\n",
    );
}

#[test]
fn ref_as_a_name_and_as_a_word() {
    snap(
        "ref_name_and_word",
        "pub extern Ref: function (T: Type) -> * Type;\n(Ref, Access) = std.memory;\na = Ref(T);\nb = memory.Ref(T);\nc = Ref T;\nd = Ref { (x: T) };\ne = 1 Ref(T);\ng = function (at: Ref(u64), old: Ref u64) { };\n",
    );
}
