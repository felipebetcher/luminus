//! The decisions P1 to P10, each with the case that needs it.
//!
//! The tree is written out in the test, so that a change of shape is read in
//! the diff and not in a snapshot file.

use lus_diag::span::{FileId, Span};
use lus_syntax::ast::{Expr, Pat, Stmt};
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

/// The tree of `source`, with the statements of the file at the top level.
fn same(source: &str, expected: &str) {
    assert_eq!(tree(source), expected, "{source}");
}

// ---- P1: what kind of statement --------------------------------------------

#[test]
fn a_match_after_an_equals_is_the_value_of_a_binding() {
    same(
        "f = function () -> R { x = match y { a => b, }; };",
        "(def f\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (let\n\
         \x20         (name x)\n\
         \x20         (match\n\
         \x20           (name y)\n\
         \x20           (branch\n\
         \x20             (name a)\n\
         \x20             (name b))))))))\n",
    );
}

#[test]
fn a_match_on_its_own_is_an_expression_statement() {
    same(
        "f = function () -> R { match y { a => b, }; };",
        "(def f\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (expr\n\
         \x20         (match\n\
         \x20           (name y)\n\
         \x20           (branch\n\
         \x20             (name a)\n\
         \x20             (name b))))))))\n",
    );
}

// ---- P2: function or lambda ------------------------------------------------

#[test]
fn the_same_list_is_a_lambda_without_an_arrow() {
    same(
        "x = function (item: pair) { item; };",
        "(def x\n\
         \x20 (lambda\n\
         \x20   (field_pat item\n\
         \x20     (name pair))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (expr\n\
         \x20         (name item))))))\n",
    );
}

#[test]
fn the_same_list_is_a_binder_list_with_an_arrow() {
    same(
        "x = function (item: pair) -> R { item; };",
        "(def x\n\
         \x20 (function\n\
         \x20   (binder 0 item\n\
         \x20     (type\n\
         \x20       (name pair)))\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (expr\n\
         \x20         (name item))))))\n",
    );
}

// ---- P3: whose body --------------------------------------------------------

#[test]
fn a_brace_after_a_result_type_is_the_body_of_the_inner_function() {
    same(
        "x = function (a: A) -> function (b: B) -> C { a; };",
        "(def x\n\
         \x20 (function\n\
         \x20   (binder 0 a\n\
         \x20     (type\n\
         \x20       (name A)))\n\
         \x20   (result\n\
         \x20     (function\n\
         \x20       (binder 0 b\n\
         \x20         (type\n\
         \x20           (name B)))\n\
         \x20       (result\n\
         \x20         (name C))\n\
         \x20       (body\n\
         \x20         (block\n\
         \x20           (expr\n\
         \x20             (name a))))))))\n",
    );
}

#[test]
fn parentheses_give_the_body_to_the_outer_function() {
    same(
        "x = function (a: A) -> (function (b: B) -> C) { a; };",
        "(def x\n\
         \x20 (function\n\
         \x20   (binder 0 a\n\
         \x20     (type\n\
         \x20       (name A)))\n\
         \x20   (result\n\
         \x20     (function\n\
         \x20       (binder 0 b\n\
         \x20         (type\n\
         \x20           (name B)))\n\
         \x20       (result\n\
         \x20         (name C))))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (expr\n\
         \x20         (name a))))))\n",
    );
}

#[test]
fn a_measure_does_not_take_the_brace_of_the_body() {
    same(
        "x = function () -> R { loop go(a) decreases m { go(a); }; };",
        "(def x\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (expr\n\
         \x20         (loop go\n\
         \x20           (loop_state a)\n\
         \x20           (decreases\n\
         \x20             (name m))\n\
         \x20           (body\n\
         \x20             (block\n\
         \x20               (expr\n\
         \x20                 (call\n\
         \x20                   (name go)\n\
         \x20                   (arg\n\
         \x20                     (name a))))))))))))\n",
    );
}

// ---- P4: marks -------------------------------------------------------------

#[test]
fn a_binder_takes_its_mark_from_the_token_in_front() {
    same(
        "x = tuple (1 a: T, * b: T, c: T);",
        "(def x\n\
         \x20 (tuple_type\n\
         \x20   (binder 1 a\n\
         \x20     (type\n\
         \x20       (name T)))\n\
         \x20   (binder * b\n\
         \x20     (type\n\
         \x20       (name T)))\n\
         \x20   (binder 0 c\n\
         \x20     (type\n\
         \x20       (name T)))))\n",
    );
}

// ---- P5: by name -----------------------------------------------------------

#[test]
fn an_argument_goes_by_name_and_decreases_is_a_name_there() {
    same(
        "x = walk(a, decreases: p);",
        "(def x\n\
         \x20 (call\n\
         \x20   (name walk)\n\
         \x20   (arg\n\
         \x20     (name a))\n\
         \x20   (arg decreases\n\
         \x20     (name p))))\n",
    );
}

// ---- P6: parentheses -------------------------------------------------------

#[test]
fn one_element_in_parentheses_is_grouping() {
    same(
        "x = (a);",
        "(def x\n\
         \x20 (name a))\n",
    );
}

#[test]
fn two_elements_are_a_tuple_and_one_may_go_by_name() {
    same(
        "x = (a, same, others: o,);",
        "(def x\n\
         \x20 (tuple\n\
         \x20   (arg\n\
         \x20     (name a))\n\
         \x20   (arg\n\
         \x20     (name same))\n\
         \x20   (arg others\n\
         \x20     (name o))))\n",
    );
}

// ---- P7: operators ---------------------------------------------------------

#[test]
fn the_operators_group_by_their_binding_power() {
    same(
        "x = a + b / 2 - c < d;",
        "(def x\n\
         \x20 (binary <\n\
         \x20   (binary -\n\
         \x20     (binary +\n\
         \x20       (name a)\n\
         \x20       (binary /\n\
         \x20         (name b)\n\
         \x20         (number 2)))\n\
         \x20     (name c))\n\
         \x20   (name d)))\n",
    );
}

#[test]
fn a_field_path_binds_tighter_than_an_operator() {
    same(
        "x = a.b + c.d;",
        "(def x\n\
         \x20 (binary +\n\
         \x20   (path\n\
         \x20     (name a)\n\
         \x20     b)\n\
         \x20   (path\n\
         \x20     (name c)\n\
         \x20     d)))\n",
    );
}

// ---- P8: postfix -----------------------------------------------------------

#[test]
fn calls_and_paths_follow_one_another() {
    same(
        "x = f(y)(z);",
        "(def x\n\
         \x20 (call\n\
         \x20   (call\n\
         \x20     (name f)\n\
         \x20     (arg\n\
         \x20       (name y)))\n\
         \x20   (arg\n\
         \x20     (name z))))\n",
    );
}

#[test]
fn a_call_in_the_middle_of_a_path() {
    same(
        "x = a.b(c).d;",
        "(def x\n\
         \x20 (path\n\
         \x20   (call\n\
         \x20     (path\n\
         \x20       (name a)\n\
         \x20       b)\n\
         \x20     (arg\n\
         \x20       (name c)))\n\
         \x20   d))\n",
    );
}

// ---- P9: patterns ----------------------------------------------------------

#[test]
fn every_kind_of_pattern() {
    same(
        "f = function () -> R {\n\
         \x20   _ = a;\n\
         \x20   name = b;\n\
         \x20   nil() = c;\n\
         \x20   (one, two) = d;\n\
         \x20   v.item.value = e;\n\
         \x20   (only) = g;\n\
         };",
        "(def f\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (let\n\
         \x20         (wildcard)\n\
         \x20         (name a))\n\
         \x20       (let\n\
         \x20         (name name)\n\
         \x20         (name b))\n\
         \x20       (let\n\
         \x20         (ctor nil)\n\
         \x20         (name c))\n\
         \x20       (let\n\
         \x20         (tuple\n\
         \x20           (field_pat\n\
         \x20             (name one))\n\
         \x20           (field_pat\n\
         \x20             (name two)))\n\
         \x20         (name d))\n\
         \x20       (let\n\
         \x20         (path v item value)\n\
         \x20         (name e))\n\
         \x20       (let\n\
         \x20         (name only)\n\
         \x20         (name g))))))\n",
    );
}

// ---- P10: lists ------------------------------------------------------------

#[test]
fn every_list_takes_a_final_comma() {
    let source = "import std.vec (Vec, new,);\n\
        T = type Self(a: A,) {\n\
        \x20   ctor(f: A,): Self(a,);\n\
        };\n\
        f = function (a: A,) -> R {\n\
        \x20   yes(room,) = test else {\n\
        \x20       no(_) => out,\n\
        \x20   };\n\
        \x20   (one, two,) = call(a, b,);\n\
        \x20   match a {\n\
        \x20       nil => zero,\n\
        \x20   };\n\
        };\n\
        g = function () -> R {\n\
        \x20   loop go(a, b,) decreases m {\n\
        \x20       go(a, b);\n\
        \x20   };\n\
        };\n";
    // It is enough that every list is read and nothing is reported.
    let printed = tree(source);
    assert!(printed.contains("(names Vec new)"), "{printed}");
    assert!(printed.contains("(loop_state b)"), "{printed}");
}

// ---- spans -----------------------------------------------------------------

#[test]
fn a_node_covers_all_of_itself() {
    let source = "name = f(a).b;";
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    assert!(diags.is_empty());
    let [stmt] = ast.stmt_list(ast.top) else {
        panic!("one statement");
    };
    // The statement holds its `;`.
    assert_eq!(ast.stmt_span(*stmt), Span::new(0, 14));
    let Stmt::Def { value, .. } = *ast.stmt(*stmt) else {
        panic!("a definition");
    };
    let path = value.expect("a value");
    assert_eq!(ast.expr_span(path), Span::new(7, 13));
    let Expr::Path { base, .. } = *ast.expr(path) else {
        panic!("a path");
    };
    assert_eq!(ast.expr_span(base), Span::new(7, 11));
}

#[test]
fn a_parenthesized_expression_keeps_the_span_of_what_is_inside() {
    let source = "x = (a);";
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    assert!(diags.is_empty());
    let [stmt] = ast.stmt_list(ast.top) else {
        panic!("one statement");
    };
    let Stmt::Def { value, .. } = *ast.stmt(*stmt) else {
        panic!("a definition");
    };
    let inner = value.expect("a value");
    assert!(matches!(ast.expr(inner), Expr::Name(_)));
    assert_eq!(ast.expr_span(inner), Span::new(5, 6));
}

#[test]
fn a_pattern_covers_all_of_itself() {
    let source = "f = function () -> R { v.item.value = e; };";
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    assert!(diags.is_empty());
    let mut found = false;
    // The binding is the only statement of the only block.
    let [stmt] = ast.stmt_list(ast.top) else {
        panic!("one statement");
    };
    let Stmt::Def { value, .. } = *ast.stmt(*stmt) else {
        panic!("a definition");
    };
    let Expr::Function(id) = *ast.expr(value.expect("a value")) else {
        panic!("a function");
    };
    let body = ast
        .function(id)
        .expect("the function")
        .body
        .expect("a body");
    let Expr::Block { stmts } = *ast.expr(body) else {
        panic!("a block");
    };
    for &inner in ast.stmt_list(stmts) {
        let Stmt::Let { pat, .. } = *ast.stmt(inner) else {
            continue;
        };
        assert!(matches!(ast.pat(pat), Pat::Path { .. }));
        assert_eq!(ast.pat_span(pat), Span::new(23, 35));
        found = true;
    }
    assert!(found, "the binding is there");
}
