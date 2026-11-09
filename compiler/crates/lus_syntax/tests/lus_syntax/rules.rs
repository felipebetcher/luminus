//! The rules of the parser of `lang.md` 2.1, each with what it accepts and
//! what it refuses.
//!
//! A tree is written flat, one line with single spaces, so that the shape a
//! rule gives is read in the test itself.

use lus_diag::codes;
use lus_diag::diagnostic::Diagnostic;
use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

/// Parses `source` and gives its tree, flat, and its diagnostics.
fn run(source: &str) -> (String, Vec<Diagnostic>) {
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    let printed = print_ast(&ast, source, &interner);
    (flat(&printed), diags)
}

/// A printed tree on one line: every line break and its indent become one
/// space.
fn flat(printed: &str) -> String {
    printed.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The tree of `source`, which has to parse with no diagnostic.
fn tree(source: &str) -> String {
    let (tree, diags) = run(source);
    let messages: Vec<&str> = diags.iter().map(|diag| diag.message.as_str()).collect();
    assert!(messages.is_empty(), "{source}\n{messages:?}");
    tree
}

/// Asserts that `source` parses to `expected`, written flat.
fn same(source: &str, expected: &str) {
    assert_eq!(tree(source), expected, "{source}");
}

/// The one error `source` gives.
fn only_error(source: &str) -> Diagnostic {
    let (_, mut diags) = run(source);
    assert_eq!(diags.len(), 1, "{source}: {diags:?}");
    diags.remove(0)
}

/// Asserts that `source` gives one LUS0001 with that message.
fn syntax(source: &str, message: &str) {
    let diag = only_error(source);
    assert_eq!(diag.code, codes::SYNTAX_ERROR, "{source}: {diag:?}");
    assert_eq!(diag.message, message, "{source}");
}

/// Asserts that `source` gives one LUS0005 with that message.
fn not_allowed(source: &str, message: &str) {
    let diag = only_error(source);
    assert_eq!(
        diag.code,
        codes::STATEMENT_NOT_ALLOWED,
        "{source}: {diag:?}"
    );
    assert_eq!(diag.message, message, "{source}");
}

/// `source` as the body of a function, so that it is read as statements of
/// a block.
fn in_block(source: &str) -> String {
    format!("f = function () {{ {source} }};")
}

// ---- rule 1: a word ---------------------------------------------------------

#[test]
fn a_word_stands_before_any_expression() {
    same("a = ghost x;", "(def a (mark ghost (name x)))");
    same("a = linear Type;", "(def a (mark linear (type)))");
    same(
        "a = free type { A };",
        "(def a (mark free (type_def (ctor_decl A))))",
    );
    same("a = ghost function ();", "(def a (mark ghost (function)))");
    same(
        "a = linear (x: T, y: T);",
        "(def a (mark linear (tuple_type (binder x (type (name T))) (binder y (type (name T))))))",
    );
    same(
        "a = linear Pointer(x);",
        "(def a (mark linear (call (name Pointer) (arg (name x)))))",
    );
    same(
        "a = ghost constant x;",
        "(def a (mark ghost (constant (name x))))",
    );
    same("a = free Self;", "(def a (mark free (self_type)))");
    // A block is a type expression too, and one of a single expression is
    // that expression.
    same(
        "a = ghost { match wide { .Yes { u64 } .No { u32 } } };",
        "(def a (mark ghost (match (name wide) (branch (ctor Yes) (block (tail (name u64)))) (branch (ctor No) (block (tail (name u32)))))))",
    );
    same(
        "a = ghost { t = T; t };",
        "(def a (mark ghost (block (let (name t) (name T)) (tail (name t)))))",
    );
    // What a word may stand on is the checker's to say.
    same("a = ghost 4;", "(def a (mark ghost (number 4)))");
    same("a = free .A;", "(def a (mark free (ctor A)))");
}

#[test]
fn a_word_before_a_match_is_a_word_on_a_type() {
    same(
        "a = ghost match o { .A { P } .B { Q } };",
        "(def a (mark ghost (match (name o) (branch (ctor A) (block (tail (name P)))) (branch (ctor B) (block (tail (name Q)))))))",
    );
    same(
        "a = linear match o { };",
        "(def a (mark linear (match (name o))))",
    );
    same(
        "a = free match o { };",
        "(def a (mark free (match (name o))))",
    );
    same(
        "a = tracked match o { };",
        "(def a (mark tracked (match (name o))))",
    );
    same(
        "f: function (held: ghost match o { .A { P } });",
        "(def f (type (function (binder held (type (mark ghost (match (name o) (branch (ctor A) (block (tail (name P)))))))))))",
    );
}

#[test]
fn a_digit_and_a_star_are_never_a_word() {
    // `0` and `1` are numbers wherever they stand, and `*` is the product.
    syntax("a = 0 x;", "found `x`, expected `;`");
    syntax("a = 1 Type;", "found `Type`, expected `;`");
    syntax("a = * T;", "found `*`, expected an expression");
    syntax("x: * Type;", "found `*`, expected an expression");
    same("a = 0;", "(def a (number 0))");
    same("a = 1 + x;", "(def a (binary + (number 1) (name x)))");
    same(
        "a = f(1, 0);",
        "(def a (call (name f) (arg (number 1)) (arg (number 0))))",
    );
}

#[test]
fn a_star_after_an_operand_is_the_product() {
    same("a = x * y;", "(def a (binary * (name x) (name y)))");
    same("a = 1 * 0;", "(def a (binary * (number 1) (number 0)))");
    // A word after the product starts its operand.
    same(
        "a = x * free T;",
        "(def a (binary * (name x) (mark free (name T))))",
    );
    same(
        "a = x * (y, z);",
        "(def a (binary * (name x) (tuple (arg (name y)) (arg (name z)))))",
    );
    syntax("a = x * * 4;", "found `*`, expected an expression");
}

// ---- rule 2: the order of the prefixes --------------------------------------

#[test]
fn the_prefixes_come_in_their_order() {
    same(
        "a = linear constant x;",
        "(def a (mark linear (constant (name x))))",
    );
    same(
        "a = tracked constant x;",
        "(def a (mark tracked (constant (name x))))",
    );
    same(
        "a = free constant T;",
        "(def a (mark free (constant (name T))))",
    );
}

#[test]
fn a_prefix_out_of_order_says_the_order() {
    syntax("a = constant tracked x;", "write `tracked constant e`");
    syntax("a = constant linear x;", "write `linear constant e`");
    syntax("a = constant ghost x;", "write `ghost constant e`");
    syntax("a = constant free T;", "write `free constant e`");
}

#[test]
fn a_prefix_written_twice_is_an_ordinary_error() {
    syntax(
        "a = tracked tracked x;",
        "found `tracked`, expected `constant` or an expression",
    );
    syntax(
        "a = constant constant x;",
        "found `constant`, expected an expression",
    );
    // Two words never meet: a word takes `constant` or an expression after it.
    syntax(
        "a = linear ghost x;",
        "found `ghost`, expected `constant` or an expression",
    );
}

#[test]
fn a_prefix_binds_looser_than_a_postfix_and_tighter_than_an_operator() {
    same(
        "a = constant x.f[i];",
        "(def a (constant (index (path (name x) f) (name i))))",
    );
    same(
        "a = constant f(x) + y;",
        "(def a (binary + (constant (call (name f) (arg (name x)))) (name y)))",
    );
    same(
        "a = x + constant y;",
        "(def a (binary + (name x) (constant (name y))))",
    );
}

// ---- rule 3: the arrow of a function -------------------------------------------

#[test]
fn the_arrow_of_a_function_follows_its_parenthesis() {
    same(
        "F = function (v: Pointer(X)) -> R;",
        "(def F (function (binder v (type (call (name Pointer) (arg (name X))))) (result (name R))))",
    );
    syntax(
        "F = function (v: X -> Y) -> R;",
        "found `->`, expected `,` or `)`",
    );
}

#[test]
fn an_arrow_after_any_other_prefix_is_an_error() {
    syntax("a = constant x -> y;", "found `->`, expected `;`");
    syntax("a = x -> y;", "found `->`, expected `;`");
}

// ---- rule 4: parentheses --------------------------------------------------------

#[test]
fn a_name_and_a_colon_start_a_tuple_type() {
    same(
        "a = (x: T, y: U = d);",
        "(def a (tuple_type (binder x (type (name T))) (binder y (type (name U)) (default (name d)))))",
    );
}

#[test]
fn anything_else_starts_a_tuple_value() {
    same(
        "a = (x, y = 1);",
        "(def a (tuple (arg (name x)) (arg y (number 1))))",
    );
    same(
        "a = (f(x), .A);",
        "(def a (tuple (arg (call (name f) (arg (name x)))) (arg (ctor A))))",
    );
}

#[test]
fn a_tuple_type_takes_binders_only() {
    syntax("a = (x: T, y = 4);", "`:` and `=` in one list");
    syntax("a = (x: T, y);", "`:` and `=` in one list");
    syntax("a = (x: T, 3);", "`:` and `=` in one list");
}

#[test]
fn a_tuple_value_takes_no_colon() {
    syntax("a = (x, y: T);", "an argument by name is `name = e`");
    syntax("a = f(size: n);", "an argument by name is `name = e`");
    syntax("a = f(x, size: n);", "an argument by name is `name = e`");
}

#[test]
fn a_list_of_one_entry_by_name_is_a_tuple_value() {
    same("a = (x = 1);", "(def a (tuple (arg x (number 1))))");
    same("a = (x = 1,);", "(def a (tuple (arg x (number 1))))");
}

#[test]
fn one_bare_name_is_a_tuple_value_and_any_other_entry_alone_is_an_error() {
    // `(name)` is the tuple whose field `name` is the variable `name`.
    same("a = (x);", "(def a (tuple (arg (name x))))");
    same("a = (x,);", "(def a (tuple (arg (name x))))");
    // Nothing else groups: `{ e }` does.
    let message = "a list of one entry is not a value: write `{ x }`";
    syntax("a = (1);", message);
    syntax("a = (f(x));", message);
    syntax("a = (x.y,);", message);
    syntax("a = ();", "there is no empty tuple");
}

#[test]
fn the_error_of_a_list_covers_its_parentheses() {
    let diag = only_error("a = (1);");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 7));
    let diag = only_error("a = ();");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 6));
}

#[test]
fn a_tuple_pattern_has_two_fields_or_one_that_binds_a_field() {
    same(
        &in_block("(a, b) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat (name a)) (field_pat (name b))) (name p))))))",
    );
    same(
        &in_block("(x = a) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat x (name a))) (name p))))))",
    );
    same(
        &in_block("(a) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat (name a))) (name p))))))",
    );
    same(
        &in_block("(a,) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat (name a))) (name p))))))",
    );
    // Nothing groups in a pattern: any other pattern alone is written bare.
    let message = "a pattern of one entry is `(name)` or `(name = pattern)`: write this one bare";
    syntax(&in_block("(_) = p;"), message);
    syntax(&in_block("(.A(x)) = p;"), message);
    syntax(&in_block("((a, b)) = p;"), message);
    syntax(&in_block("(a as b) = p;"), message);
    syntax(&in_block("() = p;"), "there is no empty tuple");
}

#[test]
fn a_path_is_never_a_pattern() {
    syntax(
        &in_block("a.b[i] = x;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        &in_block("a[0] = x;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        &in_block("(a.b, c) = x;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        &in_block("(c, a[0]) = x;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        &in_block(".Some(a.b) = x;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        "f = match x { a.b { 1 } };",
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    syntax(
        "f = function (a.b) { 1 };",
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
}

#[test]
fn a_constructor_in_a_pattern_is_written_with_a_dot() {
    syntax(
        &in_block("Some(x) = v;"),
        "a constructor is written `.name`",
    );
    syntax(
        "f = match v { Some(x) { x } };",
        "a constructor is written `.name`",
    );
}

// ---- rule 5: labels and trailing commas --------------------------------------------

#[test]
fn a_name_and_an_equals_is_a_label() {
    same(
        "a = f(x = y == z);",
        "(def a (call (name f) (arg x (binary == (name y) (name z)))))",
    );
    same(
        "a = f(x == z);",
        "(def a (call (name f) (arg (binary == (name x) (name z)))))",
    );
}

#[test]
fn every_list_takes_one_trailing_comma() {
    same("a = f(x,);", "(def a (call (name f) (arg (name x))))");
    same(
        "a = (x, y,);",
        "(def a (tuple (arg (name x)) (arg (name y))))",
    );
    same(
        "a = function (x: T,) -> T;",
        "(def a (function (binder x (type (name T))) (result (name T))))",
    );
    same(
        "a = type { A, B(x: T,), };",
        "(def a (type_def (ctor_decl A) (ctor_decl B (fields (binder x (type (name T)))))))",
    );
    same("a = [1, 2,];", "(def a (list (number 1) (number 2)))");
    same(
        "a = function (x, y,) { x };",
        "(def a (lambda (field_pat (name x)) (field_pat (name y)) (body (block (tail (name x))))))",
    );
    same(
        "a = function () { loop (i = 0,) { i } };",
        "(def a (lambda (body (block (tail (loop (loop_state i (number 0)) (body (block (tail (name i))))))))))",
    );
    same(
        &in_block(".A(x, y,) = v;"),
        "(def f (lambda (body (block (let (ctor A (fields (field_pat (name x)) (field_pat (name y)))) (name v))))))",
    );
    same(
        "(a, b,) = m;",
        "(let (tuple (field_pat (name a)) (field_pat (name b))) (name m))",
    );
}

#[test]
fn a_list_takes_one_trailing_comma_and_no_more() {
    syntax("a = f(x,,);", "found `,`, expected an expression");
    syntax("a = [1,,];", "found `,`, expected an expression");
}

// ---- rule 6: the dot -------------------------------------------------------------

#[test]
fn a_dot_where_an_operand_is_expected_starts_a_constructor() {
    same("a = .None;", "(def a (ctor None))");
    same(
        "a = .Some(value = 3);",
        "(def a (call (ctor Some) (arg value (number 3))))",
    );
    same("a = Option.Some;", "(def a (path (name Option) Some))");
}

#[test]
fn a_dot_after_a_branch_starts_the_next_pattern() {
    same(
        "a = match x { .A { 1 } .B { 2 } };",
        "(def a (match (name x) (branch (ctor A) (block (tail (number 1)))) (branch (ctor B) (block (tail (number 2))))))",
    );
}

#[test]
fn no_postfix_follows_a_primary_that_ends_in_a_brace() {
    syntax("a = { x }.f;", "found `.`, expected `;`");
    syntax("a = { x }(y);", "found `(`, expected `;`");
    syntax("a = match x { }.f;", "found `.`, expected `;`");
    syntax("a = type { A }.A;", "found `.`, expected `;`");
    syntax("a = function () { x }(y);", "found `(`, expected `;`");
    // An operator is no postfix.
    same("a = { x } + y;", "(def a (binary + (name x) (name y)))");
}

// ---- rule 7: square brackets ------------------------------------------------------

#[test]
fn a_bracket_where_an_operand_is_expected_is_a_list_or_an_array() {
    same("a = [];", "(def a (list))");
    same("a = [x];", "(def a (list (name x)))");
    same("a = [x; n];", "(def a (repeat (name x) (name n)))");
    same(
        "a = [[0; 4]; 4];",
        "(def a (repeat (repeat (number 0) (number 4)) (number 4)))",
    );
}

#[test]
fn an_array_has_one_semicolon() {
    syntax("a = [x; y; z];", "found `;`, expected `]`");
    syntax("a = [x, y; z];", "found `;`, expected `,` or `]`");
}

#[test]
fn a_bracket_after_an_operand_is_an_index() {
    same(
        "a = x[i][j];",
        "(def a (index (index (name x) (name i)) (name j)))",
    );
    syntax("a = x[i, j];", "found `,`, expected `]`");
}

#[test]
fn no_pattern_starts_with_a_bracket() {
    let message = "`[a, ..rest]` is not a pattern: write `.Prepend(a, rest)`";
    syntax(&in_block("[a, b] = x;"), message);
    syntax("a = match x { [a] { a } };", message);
    syntax("a = function ([a]) { a };", message);
}

// ---- rule 8: `function` -----------------------------------------------------------

#[test]
fn a_binder_first_is_a_function_or_its_type() {
    same(
        "a = function (x: T) -> R { x };",
        "(def a (function (binder x (type (name T))) (result (name R)) (body (block (tail (name x))))))",
    );
    same(
        "a = function (x: T) { f(x); };",
        "(def a (function (binder x (type (name T))) (body (block (expr (call (name f) (arg (name x))))))))",
    );
    same(
        "a = function (x: T) -> R;",
        "(def a (function (binder x (type (name T))) (result (name R))))",
    );
    same(
        "a = function (x: T);",
        "(def a (function (binder x (type (name T)))))",
    );
    same(
        "a = function go (x: T) -> R { go(x) };",
        "(def a (function (label go) (binder x (type (name T))) (result (name R)) (body (block (tail (call (name go) (arg (name x))))))))",
    );
}

#[test]
fn an_empty_list_is_read_from_what_follows_it() {
    same(
        "a = function () -> R { x };",
        "(def a (function (result (name R)) (body (block (tail (name x))))))",
    );
    same(
        "a = function () -> R;",
        "(def a (function (result (name R))))",
    );
    same(
        "a = function () { x };",
        "(def a (lambda (body (block (tail (name x))))))",
    );
    same(
        "a = function go () { go() };",
        "(def a (function (label go) (body (block (tail (call (name go)))))))",
    );
    same("a = function ();", "(def a (function))");
    same(
        "a = f(function (), 1);",
        "(def a (call (name f) (arg (function)) (arg (number 1))))",
    );
}

#[test]
fn anything_else_first_is_a_lambda() {
    same(
        "a = function (x) { x };",
        "(def a (lambda (field_pat (name x)) (body (block (tail (name x))))))",
    );
    same(
        "a = function (x = y, _) { y };",
        "(def a (lambda (field_pat x (name y)) (field_pat (wildcard)) (body (block (tail (name y))))))",
    );
    syntax("a = function (x);", "found `;`, expected `{`");
}

#[test]
fn a_lambda_has_no_name_and_a_type_no_label() {
    syntax("a = function go (x) { x };", "a lambda has no name");
    syntax("a = function go (x: T) -> R;", "a type has no label");
    syntax("a = function go ();", "a type has no label");
    syntax("a = function go () -> R;", "a type has no label");
    let diag = only_error("a = function go (x) { x };");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (13, 15));
}

#[test]
fn a_function_needs_its_parenthesis() {
    syntax("a = function go;", "found `;`, expected `(`");
    syntax("a = function { x };", "found `{`, expected `(`");
}

#[test]
fn a_block_takes_no_statement_of_the_top_level() {
    not_allowed(
        &in_block("public x = 1;"),
        "`public` is not allowed in a block",
    );
    not_allowed(
        &in_block("public x: T = 1;"),
        "`public` is not allowed in a block",
    );
    not_allowed(
        &in_block("external x: T;"),
        "`external` is not allowed in a block",
    );
    not_allowed(
        &in_block("x: T;"),
        "a declaration with no value is not allowed in a block",
    );
}

#[test]
fn a_definition_in_a_block_is_a_binding() {
    same(
        &in_block("x = 1; y: T = 2;"),
        "(def f (lambda (body (block (let (name x) (number 1)) (let (name y) (type (name T)) (number 2))))))",
    );
}

// ---- rule 9: blocks ---------------------------------------------------------------

#[test]
fn what_is_left_with_no_semicolon_is_the_value_of_the_block() {
    same(
        "a = { f(x); y };",
        "(def a (block (expr (call (name f) (arg (name x)))) (tail (name y))))",
    );
    same(
        "a = { f(x); };",
        "(def a (block (expr (call (name f) (arg (name x))))))",
    );
    same(
        "a = { x = [1; 2]; x };",
        "(def a (block (let (name x) (repeat (number 1) (number 2))) (tail (name x))))",
    );
}

#[test]
fn a_block_of_one_expression_is_that_expression() {
    same("a = { x };", "(def a (name x))");
    same("a = { { x } };", "(def a (name x))");
    same("a = { };", "(def a (block))");
}

#[test]
fn a_body_keeps_its_block() {
    same(
        "a = function () { x };",
        "(def a (lambda (body (block (tail (name x))))))",
    );
    same(
        "a = match v { _ { x } };",
        "(def a (match (name v) (branch (wildcard) (block (tail (name x))))))",
    );
    same(
        "a = function () { loop () { x } };",
        "(def a (lambda (body (block (tail (loop (body (block (tail (name x))))))))))",
    );
}

#[test]
fn a_binding_needs_its_semicolon_even_last() {
    syntax(
        "a = function (y: u64) -> u64 { x = f(y) };",
        "found `}`, expected `;`",
    );
}

#[test]
fn a_last_expression_ends_at_the_brace() {
    syntax("a = { x y };", "found `y`, expected `;` or `}`");
}

// ---- rule 10: a binding or a statement ----------------------------------------------

#[test]
fn an_equals_first_makes_a_binding() {
    same(
        &in_block("x = e;"),
        "(def f (lambda (body (block (let (name x) (name e))))))",
    );
    syntax(
        &in_block("x.f = e;"),
        "a path is not a pattern: a write is `mutable x.f = e`",
    );
    same(
        &in_block("f(x == e);"),
        "(def f (lambda (body (block (expr (call (name f) (arg (binary == (name x) (name e)))))))))",
    );
}

#[test]
fn the_top_level_takes_a_tuple_pattern_only() {
    same(
        "(a, b) = m;",
        "(let (tuple (field_pat (name a)) (field_pat (name b))) (name m))",
    );
    not_allowed(
        ".Some(x) = found;",
        "a pattern binding is not allowed at the top level",
    );
    not_allowed(
        "_ = found;",
        "a pattern binding is not allowed at the top level",
    );
    not_allowed("f(x);", "an expression is not allowed at the top level");
    not_allowed("(a, b);", "an expression is not allowed at the top level");
    syntax("= 1;", "found `=`, expected a statement");
}

#[test]
fn a_statement_of_the_top_level_that_starts_with_a_name_is_a_definition() {
    syntax("cell.value = 1;", "found `.`, expected `=`");
    syntax("f(x) = 1;", "found `(`, expected `=`");
    syntax("x: T y;", "found `y`, expected `=` or `;`");
    let diag = only_error("cell.value = 1;");
    assert_eq!(diag.loc.span.start, 4);
}

// ---- rule 11: `match` ---------------------------------------------------------------

#[test]
fn a_scrutinee_takes_its_prefixes() {
    same(
        "a = match v.pointer { };",
        "(def a (match (address_of (name v))))",
    );
    same(
        "a = match constant v.x { };",
        "(def a (match (constant (path (name v) x))))",
    );
    same(
        "a = match f(x) == 0 { };",
        "(def a (match (binary == (call (name f) (arg (name x))) (number 0))))",
    );
}

#[test]
fn as_stands_on_the_branch() {
    syntax("a = match v as w { };", "put `as` on the branch");
    let diag = only_error("a = match v as w { };");
    assert_eq!(diag.loc.span.start, 12);
}

#[test]
fn a_branch_is_a_pattern_and_a_block() {
    syntax("a = match v { .A => 1 };", "found `=>`, expected `{`");
    syntax(
        "a = match v { .A { 1 }, .B { 2 } };",
        "found `,`, expected a pattern",
    );
    syntax("a = match v { .A 1 };", "found `1`, expected `{`");
}

// ---- rule 12: `loop` ----------------------------------------------------------------

#[test]
fn a_loop_has_a_label_states_and_unbounded() {
    same(
        "a = loop go (i: u64 = 0, t) unbounded { t };",
        "(def a (loop (label go) (loop_state i (type (name u64)) (number 0)) (loop_state t) (unbounded) (body (block (tail (name t))))))",
    );
    same("a = loop () { };", "(def a (loop (body (block))))");
}

#[test]
fn a_loop_has_no_result_type() {
    syntax(
        "a = loop (i = 0) -> u64 { i };",
        "a loop has no result type: the binding does",
    );
    syntax("a = loop { i };", "found `{`, expected `(`");
    syntax(
        "a = loop () decreases { i };",
        "found `decreases`, expected `{`",
    );
}

// ---- rule 13: constructors ------------------------------------------------------------

#[test]
fn constructors_are_separated_by_commas() {
    same(
        "a = type { public A, B(x: T): Self, };",
        "(def a (type_def (ctor_decl (public) A) (ctor_decl B (fields (binder x (type (name T)))) (type (self_type)))))",
    );
    syntax("a = type { A; B };", "constructors are separated by `,`");
    syntax("a = type { A B };", "found `B`, expected `,` or `}`");
    syntax("a = type { 1 };", "found `1`, expected a constructor");
}

// ---- rule 14: `as` ------------------------------------------------------------------

#[test]
fn as_binds_to_the_pattern_on_its_left_once() {
    same(
        &in_block("(a, b as c) as d = p;"),
        "(def f (lambda (body (block (let (as d (tuple (field_pat (name a)) (field_pat (as c (name b))))) (name p))))))",
    );
    syntax(
        "a = match v { x as y as z { 1 } };",
        "found `as`, expected `{`",
    );
    syntax(&in_block("x as y as z = v;"), "found `as`, expected `=`");
    syntax(&in_block("x as .A = v;"), "found `.`, expected a name");
}

// ---- rule 15: `public` -----------------------------------------------------------------

#[test]
fn pub_stands_before_each_entry_of_a_module_pattern() {
    same(
        "(public a, public b = c) = m;",
        "(let (tuple (field_pat (public) (name a)) (field_pat (public) b (name c))) (name m))",
    );
    syntax("public (a, b) = m;", "`public` goes before each name");
}

#[test]
fn pub_below_the_top_level_is_not_allowed() {
    let message = "`public` in a pattern is not allowed below the top level";
    not_allowed(&in_block("(public a, b) = m;"), message);
    not_allowed("a = match v { .A(public x) { x } };", message);
    not_allowed("((public a, b), c) = m;", message);
    not_allowed("a = function (public x) { x };", message);
}

// ---- rule 17: the old spellings ------------------------------------------------------

#[test]
fn import_and_axiom_are_ordinary_errors() {
    not_allowed(
        "import memory;",
        "an expression is not allowed at the top level",
    );
    syntax("axiom x: T;", "found `x`, expected `=`");
    // They are plain names everywhere else.
    same(
        "import = axiom(return, tuple, decreases);",
        "(def import (call (name axiom) (arg (name return)) (arg (name tuple)) (arg (name decreases))))",
    );
}

// ---- rule 18: the ordinary message ---------------------------------------------------

#[test]
fn an_error_with_no_message_of_its_own_names_what_was_found_and_expected() {
    syntax("x = f(a;", "found `;`, expected `,` or `)`");
    syntax("x = 1", "found end of file, expected `;`");
    syntax("match = 1;", "found `match`, expected a statement");
    syntax("x = );", "found `)`, expected an expression");
    syntax("x = \"s\" \"t\";", "found a string, expected `;`");
    let diag = only_error("x = f(a;");
    assert_eq!(diag.data.len(), 2);
}

// ---- more cases of rules 1, 5, 8, 15 and 17 -----------------------------------

#[test]
fn a_number_before_another_operand_is_a_number() {
    syntax("a = 0 self;", "found `self`, expected `;`");
    syntax("a = 0 _;", "found `_`, expected `;`");
    syntax("a = 0 { x };", "found `{`, expected `;`");
    syntax("a = 0 \"s\";", "found a string, expected `;`");
    same("a = 0 .A;", "(def a (path (number 0) A))");
}

#[test]
fn a_tuple_type_and_the_parameters_of_a_type_take_a_trailing_comma() {
    same(
        "a = (x: T, y: U,);",
        "(def a (tuple_type (binder x (type (name T))) (binder y (type (name U)))))",
    );
    same(
        "a = type (x: T,) { };",
        "(def a (type_def (params (binder x (type (name T))))))",
    );
}

#[test]
fn the_last_expression_of_a_block_takes_no_statement_of_the_top_level() {
    not_allowed(
        "f = function () { external x: T };",
        "`external` is not allowed in a block",
    );
    not_allowed(
        "f = function () { public x };",
        "`public` is not allowed in a block",
    );
    not_allowed(
        "f = function () { x: T };",
        "a declaration with no value is not allowed in a block",
    );
    not_allowed(
        "a = { a; x: T };",
        "a declaration with no value is not allowed in a block",
    );
}

#[test]
fn pub_goes_before_a_name_only() {
    for source in [
        "(public _, c) = m;",
        "(public .A(x), c) = m;",
        "(public (a, b), c) = m;",
    ] {
        syntax(source, "`public` goes before each name");
    }
    let (_, diags) = run("(public _, public .A(x), public (a, b), c) = m;");
    let starts: Vec<u32> = diags.iter().map(|diag| diag.loc.span.start).collect();
    assert_eq!(starts, vec![1, 11, 25]);
    assert!(
        diags
            .iter()
            .all(|diag| diag.message == "`public` goes before each name")
    );
    same(
        "(public a as b, c) = m;",
        "(let (tuple (field_pat (public) (as b (name a))) (field_pat (name c))) (name m))",
    );
}

#[test]
fn a_bracket_at_the_top_level_gives_the_message_of_a_list_pattern() {
    syntax(
        "[a] = m;",
        "`[a, ..rest]` is not a pattern: write `.Prepend(a, rest)`",
    );
    not_allowed("[a];", "an expression is not allowed at the top level");
}

// ---- the grammar of places: the differences of `lang.md` 2.1 -------------------------

#[test]
fn place_words_are_reserved() {
    // 1. `dereference`, `pointer` and `mutable` are reserved words.
    let message = "found `dereference`, expected a statement";
    syntax("dereference = 1;", message);
    syntax("pointer = 1;", "found `pointer`, expected a statement");
    syntax(&in_block("mutable = 1;"), "found `=`, expected a name");
    syntax(
        "a = type { A(dereference: T) };",
        "found `dereference`, expected a name",
    );
    syntax(
        "a = function (dereference: u64);",
        "found `dereference`, expected a pattern",
    );
    // The near words are names.
    same("Refs = 1;", "(def Refs (number 1))");
    same("derefs = Mutt;", "(def derefs (name Mutt))");
    // `Pointer` is a name, the type former of `memory.lus`.
    same("Pointer = 1;", "(def Pointer (number 1))");
    same(
        "a = f(Pointer = 1);",
        "(def a (call (name f) (arg Pointer (number 1))))",
    );
}

#[test]
fn a_word_goes_before_const_and_before_a_list() {
    // 3. `constant` before a type is a type, so a word goes before it.
    same(
        "a = ghost constant x;",
        "(def a (mark ghost (constant (name x))))",
    );
    same(
        "a = free constant x;",
        "(def a (mark free (constant (name x))))",
    );
    // `pointer` and `mutable` start no operand, and a list is an operand.
    syntax(
        "a = linear pointer x;",
        "found `pointer`, expected an expression",
    );
    syntax(
        "a = linear mutable x;",
        "found `mutable`, expected an expression",
    );
    same("a = ghost [x];", "(def a (mark ghost (list (name x))))");
}

#[test]
fn deref_is_a_step_after_an_operand() {
    // 4. `.dereference`, a postfix.
    same("a = p.dereference;", "(def a (dereference (name p)))");
    same(
        "a = p.dereference.f[i];",
        "(def a (index (path (dereference (name p)) f) (name i)))",
    );
    same(
        "a = f(x).dereference;",
        "(def a (dereference (call (name f) (arg (name x)))))",
    );
    same(
        "a = p.dereference.dereference;",
        "(def a (dereference (dereference (name p))))",
    );
    // `.val` is an ordinary field again.
    same("a = p.val;", "(def a (path (name p) val))");
    // No postfix after a primary that ends in `}`, `.dereference` included.
    syntax("a = { x }.dereference;", "found `.`, expected `;`");
}

#[test]
fn a_write_is_a_statement_of_its_own() {
    // 5. `mutable name step* = expr ;`.
    same(
        &in_block("mutable x = 1;"),
        "(def f (lambda (body (block (write (name x) (number 1))))))",
    );
    same(
        &in_block("mutable x.f[i].dereference.g = e;"),
        "(def f (lambda (body (block (write (path (dereference (index (path (name x) f) (name i))) g) (name e))))))",
    );
    same(
        &in_block("mutable w = y.pointer;"),
        "(def f (lambda (body (block (write (name w) (address_of (name y)))))))",
    );
    // A statement that starts with `mutable` is a write, and `mutable` stands
    // nowhere else.
    syntax(&in_block("mutable x;"), "found `;`, expected `=`");
    syntax(
        &in_block("mutable x -> T;"),
        "a write goes to a path: a name and its steps",
    );
    syntax("a = mutable x;", "found `mutable`, expected an expression");
    syntax(
        &in_block("f(mutable x);"),
        "found `mutable`, expected an expression",
    );
    // An `=` inside a bracket is a label of an argument, not a write.
    same(
        &in_block("f(x.pointer, n = 1);"),
        "(def f (lambda (body (block (expr (call (name f) (arg (address_of (name x))) (arg n (number 1))))))))",
    );
}

#[test]
fn a_write_goes_to_a_path_and_to_a_block() {
    syntax(
        &in_block("mutable g(x).f = 1;"),
        "a write goes to a path: a name and its steps",
    );
    syntax(&in_block("mutable (x) = 1;"), "found `(`, expected a name");
    syntax(&in_block("mutable x.f = 1"), "found `}`, expected `;`");
    syntax(
        &in_block("mutable x.f = ;"),
        "found `;`, expected an expression",
    );
    not_allowed(
        "mutable x.f = 1;",
        "a write is not allowed at the top level",
    );
}

#[test]
fn a_path_is_no_pattern_nested_in_another() {
    // 5. Nested in a tuple, a constructor or a branch.
    let message = "a path is not a pattern: a write is `mutable x.f = e`";
    syntax(&in_block("(a, x.f) = p;"), message);
    syntax(&in_block("(a, x[0]) = p;"), message);
    syntax(&in_block(".Pair(a, x.f) = p;"), message);
    syntax(&in_block("(a = x.f, b) = p;"), message);
    syntax(&in_block("match v { a.b { 1 } };"), message);
    syntax("f = function (x.f) { 1 };", message);
}

#[test]
fn a_tuple_type_of_one_field_is_legal() {
    // 6. `(x: T)`, with or without the trailing comma.
    same(
        "a = (x: T);",
        "(def a (tuple_type (binder x (type (name T)))))",
    );
    same(
        "a = (x: T,);",
        "(def a (tuple_type (binder x (type (name T)))))",
    );
    same(
        "a = (x: T = d);",
        "(def a (tuple_type (binder x (type (name T)) (default (name d)))))",
    );
    // The value and the pattern of one field were legal already.
    same("a = (x = e);", "(def a (tuple (arg x (name e))))");
    same(
        &in_block("(x = p) = q;"),
        "(def f (lambda (body (block (let (tuple (field_pat x (name p))) (name q))))))",
    );
    // One bare name is the field of that name; any other `(e)`, and `()`,
    // stay errors.
    same("a = (e);", "(def a (tuple (arg (name e))))");
    syntax(
        "a = (1);",
        "a list of one entry is not a value: write `{ x }`",
    );
    syntax("a = ();", "there is no empty tuple");
}

#[test]
fn a_list_or_an_array_is_a_value_the_parser_reads_in_any_place() {
    // 7. The same nodes in a type position: the checker refuses them.
    same(
        "a = function (x: [T; n]) -> [T];",
        "(def a (function (binder x (type (repeat (name T) (name n)))) (result (list (name T)))))",
    );
}

// ---- the mark `tracked` ---------------------------------------------------------

#[test]
fn tracked_is_a_mark_in_each_of_its_four_places() {
    same(
        "f: function (made: tracked Option(T));",
        "(def f (type (function (binder made (type (mark tracked (call (name Option) (arg (name T)))))))))",
    );
    same("a = tracked Type;", "(def a (mark tracked (type)))");
    same(
        "a = tracked type { A };",
        "(def a (mark tracked (type_def (ctor_decl A))))",
    );
    same(
        "a = tracked function (h: Host) -> (h);",
        "(def a (mark tracked (function (binder h (type (name Host))) (result (tuple_type (given h))))))",
    );
}

#[test]
fn tracked_is_always_a_mark() {
    // Whatever follows it: what it may stand on is the checker's to say.
    same("a = tracked 4;", "(def a (mark tracked (number 4)))");
    same("a = tracked .A;", "(def a (mark tracked (ctor A)))");
    same(
        "a = tracked (x: T);",
        "(def a (mark tracked (tuple_type (binder x (type (name T))))))",
    );
    // It stands where a mark does: first, and once.
    same(
        "a = tracked constant T;",
        "(def a (mark tracked (constant (name T))))",
    );
    syntax("a = constant tracked T;", "write `tracked constant e`");
    syntax(
        "a = tracked tracked T;",
        "found `tracked`, expected `constant` or an expression",
    );
    syntax(
        "a = tracked ghost T;",
        "found `ghost`, expected `constant` or an expression",
    );
    // It binds looser than a postfix and tighter than an operator.
    same(
        "a = tracked f(x) + y;",
        "(def a (binary + (mark tracked (call (name f) (arg (name x)))) (name y)))",
    );
}

#[test]
fn tracked_is_a_reserved_word() {
    syntax("tracked = 1;", "found `tracked`, expected a statement");
    syntax("a = x.tracked;", "found `tracked`, expected a name");
    syntax(
        "a = type { A(tracked: T) };",
        "found `tracked`, expected a name",
    );
    syntax(
        &in_block("tracked = 1;"),
        "found `tracked`, expected a pattern",
    );
    syntax(
        "(tracked) = std.memory;",
        "found `tracked`, expected a pattern",
    );
    // The near words are names.
    same("tracks = Tracked;", "(def tracks (name Tracked))");
}

// ---- `free`, `linear` and `ghost` -----------------------------------------------

#[test]
fn a_word_is_a_prefix_wherever_an_operand_starts() {
    same("x: linear T;", "(def x (type (mark linear (name T))))");
    same(
        "x: ghost constant T;",
        "(def x (type (mark ghost (constant (name T)))))",
    );
    // A word binds tighter than the product after its operand.
    same(
        "a = free T * U;",
        "(def a (binary * (mark free (name T)) (name U)))",
    );
    same(
        "a = linear T * ghost U;",
        "(def a (binary * (mark linear (name T)) (mark ghost (name U))))",
    );
    // In an argument list each entry starts an operand.
    same(
        "a = f(free T, 1 * n, ghost U);",
        "(def a (call (name f) (arg (mark free (name T))) (arg (binary * (number 1) (name n))) (arg (mark ghost (name U)))))",
    );
}

#[test]
fn each_word_is_reserved() {
    for word in ["free", "linear", "ghost"] {
        syntax(
            &format!("{word} = 1;"),
            &format!("found `{word}`, expected a statement"),
        );
        syntax(
            &format!("a = x.{word};"),
            &format!("found `{word}`, expected a name"),
        );
        syntax(
            &format!("a = type {{ A({word}: T) }};"),
            &format!("found `{word}`, expected a name"),
        );
    }
    // The near words are names.
    same(
        "freeing_appends_cell_to_free_chain = ghosts;",
        "(def freeing_appends_cell_to_free_chain (name ghosts))",
    );
    same("linearly = Free;", "(def linearly (name Free))");
}

// ---- the steps `.pointer` and `.dereference` ----------------------------------------------

#[test]
fn ref_is_a_postfix_after_an_operand() {
    same("a = x.pointer;", "(def a (address_of (name x)))");
    same(
        "a = point.x.pointer;",
        "(def a (address_of (path (name point) x)))",
    );
    same(
        "a = buffer[i].pointer;",
        "(def a (address_of (index (name buffer) (name i))))",
    );
    same(
        "a = p.dereference.pointer;",
        "(def a (address_of (dereference (name p))))",
    );
    same(
        "a = x.pointer.dereference;",
        "(def a (dereference (address_of (name x))))",
    );
    same(
        "a = f(x).pointer;",
        "(def a (address_of (call (name f) (arg (name x)))))",
    );
    same(
        "a = swap(a = first.pointer, b = second.pointer);",
        "(def a (call (name swap) (arg a (address_of (name first))) (arg b (address_of (name second)))))",
    );
    // A postfix binds tighter than a prefix and than an operator.
    same(
        "a = constant table.pointer;",
        "(def a (constant (address_of (name table))))",
    );
    same(
        "a = x.pointer == y.pointer;",
        "(def a (binary == (address_of (name x)) (address_of (name y))))",
    );
}

#[test]
fn ref_is_no_step_of_a_write() {
    let told = "`.pointer` is no step of a write: a write goes to a place";
    syntax(&in_block("mutable x.pointer = 1;"), told);
    syntax(&in_block("mutable x.f.pointer = 1;"), told);
    syntax(&in_block("mutable x[i].pointer.f = 1;"), told);
    // `.dereference` is one, and `.pointer` stands in the value.
    same(
        &in_block("mutable p.dereference = q.pointer;"),
        "(def f (lambda (body (block (write (dereference (name p)) (address_of (name q)))))))",
    );
}

#[test]
fn ref_is_no_step_of_a_pattern() {
    let message = "a path is not a pattern: a write is `mutable x.f = e`";
    syntax(&in_block("x.pointer = 1;"), message);
    syntax(&in_block("(a, x.pointer) = p;"), message);
    syntax("a = match v { x.pointer { 0 } };", message);
    syntax("a = function (x.pointer) { 0 };", message);
}

#[test]
fn the_name_ref_and_the_step_ref_stand_side_by_side() {
    // `Pointer` is the name of the library, applied like any name.
    same(
        "a = Pointer(T);",
        "(def a (call (name Pointer) (arg (name T))))",
    );
    // `.pointer` after an operand is the step, and `pointer` stands after a dot
    // only.
    same("a = p.pointer;", "(def a (address_of (name p)))");
    syntax("a = pointer p;", "found `pointer`, expected an expression");
    same(
        &in_block("at: Pointer(u64) = x.pointer;"),
        "(def f (lambda (body (block (let (name at) (type (call (name Pointer) (arg (name u64)))) (address_of (name x)))))))",
    );
}

#[test]
fn ref_is_a_name_and_a_step_after_a_dot() {
    same(
        "a = Pointer(T);",
        "(def a (call (name Pointer) (arg (name T))))",
    );
    same(
        "public external Pointer: function (T: Type) -> free Type;",
        "(external (public) Pointer (type (function (binder T (type (type))) (result (mark free (type))))))",
    );
    same(
        "(Pointer, Access) = std.memory;",
        "(let (tuple (field_pat (name Pointer)) (field_pat (name Access))) (path (name std) memory))",
    );
    same(
        "(Access, Pointer) = std.memory;",
        "(let (tuple (field_pat (name Access)) (field_pat (name Pointer))) (path (name std) memory))",
    );
    same("Pointer = 1;", "(def Pointer (number 1))");
    same(
        "a = memory.Pointer;",
        "(def a (path (name memory) Pointer))",
    );
    same(
        "a = memory.Pointer(T);",
        "(def a (call (path (name memory) Pointer) (arg (name T))))",
    );
    // A mark goes before the name as before any name.
    same(
        "a = ghost Pointer(T);",
        "(def a (mark ghost (call (name Pointer) (arg (name T)))))",
    );
    // Alone it is a name too.
    same("a = Pointer;", "(def a (name Pointer))");
    same("a = [Pointer];", "(def a (list (name Pointer)))");
}

// ---- `constant` before a type ---------------------------------------------------------

#[test]
fn const_stands_before_a_type() {
    same(
        "f: function (ord: constant Ord(T), n: constant u64);",
        "(def f (type (function (binder ord (type (constant (call (name Ord) (arg (name T)))))) (binder n (type (constant (name u64)))))))",
    );
    same(
        "f: function () -> constant Heap;",
        "(def f (type (function (result (constant (name Heap))))))",
    );
}

// ---- the result after `->` ---------------------------------------------------------

#[test]
fn after_an_arrow_a_list_is_a_tuple_type_whatever_its_first_entry() {
    same(
        "f: function (host: Host) -> (host);",
        "(def f (type (function (binder host (type (name Host))) (result (tuple_type (given host))))))",
    );
    same(
        "f: function (read: A) -> (got: T, read);",
        "(def f (type (function (binder read (type (name A))) (result (tuple_type (binder got (type (name T))) (given read))))))",
    );
    same(
        "f: function (a: A, b: B) -> (a, b);",
        "(def f (type (function (binder a (type (name A))) (binder b (type (name B))) (result (tuple_type (given a) (given b))))))",
    );
    same(
        "f: function (a: A) -> (a, b: B = d,);",
        "(def f (type (function (binder a (type (name A))) (result (tuple_type (given a) (binder b (type (name B)) (default (name d))))))))",
    );
    // With a body, which follows the list.
    same(
        "f = function (host: Host) -> (host) { g(); };",
        "(def f (function (binder host (type (name Host))) (result (tuple_type (given host))) (body (block (expr (call (name g)))))))",
    );
    // A tuple type of binders only is the one it was.
    same(
        "f: function () -> (x: T);",
        "(def f (type (function (result (tuple_type (binder x (type (name T))))))))",
    );
}

#[test]
fn an_entry_of_a_result_is_a_binder_or_a_bare_name() {
    syntax("f: function () -> ();", "there is no empty tuple");
    // A bare entry with a default is an implicit field of that name
    // (`lang.md` 2.1); the checker asks whether a parameter has the name.
    tree("f: function () -> (a = 1);");
    syntax("f: function () -> (g(x));", "found `(`, expected `:`");
    syntax(
        "f: function () -> (ghost T);",
        "found `ghost`, expected a name",
    );
    syntax("f: function () -> (_);", "found `_`, expected a name");
    syntax("f: function () -> (a b);", "found `b`, expected `:`");
}

#[test]
fn a_tuple_type_has_a_bare_entry_nowhere_else() {
    syntax("a = (x: T, y);", "`:` and `=` in one list");
    syntax("f: function (a: A, b);", "found `)`, expected `:`");
    syntax("a = type { A(x: T, y) };", "found `)`, expected `:`");
    // The list has to stand right after the arrow: after a mark it is a
    // value, as anywhere.
    same(
        "f: function () -> ghost (a, b);",
        "(def f (type (function (result (mark ghost (tuple (arg (name a)) (arg (name b))))))))",
    );
    // In a block one bare name is a value, the field of its name, and a
    // binder beside a bare entry is still an error.
    same(
        "f: function () -> { (a) };",
        "(def f (type (function (result (tuple (arg (name a)))))))",
    );
    syntax(
        "f: function () -> { (a: A, b) };",
        "`:` and `=` in one list",
    );
}

// ---- one entry in parentheses ----------------------------------------------------

#[test]
fn one_entry_binds_a_field_in_a_pattern_and_is_the_field_of_its_name_in_a_value() {
    same(
        &in_block("(got) = f(x);"),
        "(def f (lambda (body (block (let (tuple (field_pat (name got))) (call (name f) (arg (name x))))))))",
    );
    same(
        &in_block("(got = found) = f(x);"),
        "(def f (lambda (body (block (let (tuple (field_pat got (name found))) (call (name f) (arg (name x))))))))",
    );
    // In a value one bare name is the tuple whose field of that name is
    // the variable.
    same(
        &in_block("x = (got);"),
        "(def f (lambda (body (block (let (name x) (tuple (arg (name got))))))))",
    );
    same(
        &in_block("(got)"),
        "(def f (lambda (body (block (tail (tuple (arg (name got))))))))",
    );
    same(
        &in_block("(got) == f(x);"),
        "(def f (lambda (body (block (expr (binary == (tuple (arg (name got))) (call (name f) (arg (name x)))))))))",
    );
    // Nothing groups: any other entry alone is an error.
    let message = "a list of one entry is not a value: write `{ x }`";
    syntax(&in_block("x = (f(got));"), message);
    syntax(&in_block("(1)"), message);
}

#[test]
fn one_entry_stands_in_every_tuple_pattern() {
    same(
        "(Pointer) = std.memory;",
        "(let (tuple (field_pat (name Pointer))) (path (name std) memory))",
    );
    same(
        "(public heap) = std.memory;",
        "(let (tuple (field_pat (public) (name heap))) (path (name std) memory))",
    );
    same(
        &in_block(".Some(value = (at)) = made else { .None { 0 } };"),
        "(def f (lambda (body (block (let (ctor Some (fields (field_pat value (tuple (field_pat (name at)))))) (name made) (else (branch (ctor None) (block (tail (number 0))))))))))",
    );
    same(
        "a = match p { (got) { got } };",
        "(def a (match (name p) (branch (tuple (field_pat (name got))) (block (tail (name got))))))",
    );
    same(
        "a = function ((got), n) { got };",
        "(def a (lambda (field_pat (tuple (field_pat (name got)))) (field_pat (name n)) (body (block (tail (name got))))))",
    );
}

// ---- `as` in a binding ------------------------------------------------------------

#[test]
fn as_names_the_pattern_of_a_plain_binding() {
    same(
        &in_block("(a, b) as pair = p;"),
        "(def f (lambda (body (block (let (as pair (tuple (field_pat (name a)) (field_pat (name b)))) (name p))))))",
    );
    same(
        &in_block(".Some(v) as whole = o else { .None { 0 } };"),
        "(def f (lambda (body (block (let (as whole (ctor Some (fields (field_pat (name v))))) (name o) (else (branch (ctor None) (block (tail (number 0))))))))))",
    );
    same(
        &in_block("(got) as all = f(x);"),
        "(def f (lambda (body (block (let (as all (tuple (field_pat (name got)))) (call (name f) (arg (name x))))))))",
    );
    syntax(&in_block("a as b as c = p;"), "found `as`, expected `=`");
}

// ---- or-patterns ------------------------------------------------------------------

#[test]
fn an_or_pattern_nests_to_the_left_and_as_takes_it_whole() {
    same(
        &in_block("x = match n { .A | .B(y) | .C { 0 } _ { 1 } };"),
        "(def f (lambda (body (block (let (name x) (match (name n) (branch (or (or (ctor A) (ctor B (fields (field_pat (name y))))) (ctor C)) (block (tail (number 0)))) (branch (wildcard) (block (tail (number 1))))))))))",
    );
    same(
        &in_block("x = match n { .Some(.A | .B) as w { 0 } _ { 1 } };"),
        "(def f (lambda (body (block (let (name x) (match (name n) (branch (as w (ctor Some (fields (field_pat (or (ctor A) (ctor B)))))) (block (tail (number 0)))) (branch (wildcard) (block (tail (number 1))))))))))",
    );
    syntax(
        &in_block("x = match n { | .A { 0 } };"),
        "found `|`, expected a pattern",
    );
}

// ---- the operators -----------------------------------------------------------------

/// The flat tree of `lhs operation rhs`.
fn binary(op: &str, lhs: &str, rhs: &str) -> String {
    format!("(binary {op} {lhs} {rhs})")
}

/// The flat tree of the name `text`.
fn name(text: &str) -> String {
    format!("(name {text})")
}

/// Asserts that `tight` binds tighter than `loose`, on both sides of it.
fn binds_tighter(tight: &str, loose: &str) {
    let (a, b, c) = (name("a"), name("b"), name("c"));
    let right = binary(loose, &a, &binary(tight, &b, &c));
    same(
        &format!("x = a {loose} b {tight} c;"),
        &format!("(def x {right})"),
    );
    let left = binary(loose, &binary(tight, &a, &b), &c);
    same(
        &format!("x = a {tight} b {loose} c;"),
        &format!("(def x {left})"),
    );
}

/// Asserts that `first` and `second` are of one level, left associative.
fn one_level(first: &str, second: &str) {
    let (a, b, c) = (name("a"), name("b"), name("c"));
    let tree = binary(second, &binary(first, &a, &b), &c);
    same(
        &format!("x = a {first} b {second} c;"),
        &format!("(def x {tree})"),
    );
}

#[test]
fn every_operator_is_read() {
    for op in ["*", "/", "%", "+", "-", "<", "=="] {
        let tree = binary(op, &name("a"), &name("b"));
        same(&format!("x = a {op} b;"), &format!("(def x {tree})"));
        same(&format!("x = a{op}b;"), &format!("(def x {tree})"));
    }
}

#[test]
fn no_operator_of_bits_is_read() {
    // The operations of bits are functions of `fixed_integers.lus` (`lang.md`
    // 2.12): `&` and `^` start no token, `|` is the token of an or-pattern
    // and no operator, and `<<` and `>>` are two `<` and two `>`.
    for op in ["&", "^"] {
        let only = only_error(&format!("x = a {op} b;"));
        assert_eq!(only.code, codes::CHARACTER_STARTS_NO_TOKEN, "{op}");
    }
    syntax("x = a | b;", "found `|`, expected `;`");
    syntax("x = a << b;", "found `<`, expected an expression");
    syntax("x = a >> b;", "found `>`, expected an expression");
}

#[test]
fn a_product_binds_tighter_than_a_sum() {
    for tight in ["*", "/", "%"] {
        for loose in ["+", "-"] {
            binds_tighter(tight, loose);
        }
    }
}

#[test]
fn a_sum_binds_tighter_than_a_comparison() {
    for tight in ["+", "-"] {
        binds_tighter(tight, "<");
        binds_tighter(tight, "==");
    }
}

#[test]
fn the_first_two_levels_are_left_associative() {
    for (first, second) in [
        ("*", "*"),
        ("*", "/"),
        ("/", "%"),
        ("%", "*"),
        ("/", "/"),
        ("+", "-"),
        ("-", "+"),
        ("-", "-"),
    ] {
        one_level(first, second);
    }
}

#[test]
fn the_three_levels_in_one_expression() {
    same(
        "x = a * b + c == d;",
        "(def x (binary == (binary + (binary * (name a) (name b)) (name c)) (name d)))",
    );
    same(
        "x = a < b * c - d;",
        "(def x (binary < (name a) (binary - (binary * (name b) (name c)) (name d))))",
    );
}

#[test]
fn the_six_comparisons_share_the_loosest_level() {
    for (written, printed) in [
        ("<", "<"),
        ("<=", "<="),
        (">", ">"),
        (">=", ">="),
        ("==", "=="),
        ("!=", "!="),
    ] {
        same(
            &format!("x = a + b {written} c * d;"),
            &format!(
                "(def x (binary {printed} (binary + (name a) (name b)) (binary * (name c) (name d))))"
            ),
        );
    }
}

#[test]
fn a_comparison_does_not_chain_with_any_level_under_it() {
    let message = "comparisons do not chain";
    syntax("x = a < b < c;", message);
    syntax("x = a == b == c;", message);
    syntax("x = a < b == c;", message);
    syntax("x = a == b < c;", message);
    syntax("x = a + b < c * d < e;", message);
    syntax("x = a <= b > c;", message);
    syntax("x = a >= b != c;", message);
    syntax("x = a != b <= c;", message);
    // A block holds a comparison of its own.
    same(
        "x = { a < b } == c;",
        "(def x (binary == (binary < (name a) (name b)) (name c)))",
    );
}

#[test]
fn a_slash_takes_any_operand() {
    same("x = a / b;", "(def x (binary / (name a) (name b)))");
    same("x = 1/2;", "(def x (binary / (number 1) (number 2)))");
    same(
        "x = Access(at, value, part = 1/2);",
        "(def x (call (name Access) (arg (name at)) (arg (name value)) (arg part (binary / (number 1) (number 2)))))",
    );
    same(
        "x = a / f(b).c;",
        "(def x (binary / (name a) (path (call (name f) (arg (name b))) c)))",
    );
}

#[test]
fn a_postfix_and_a_prefix_bind_tighter_than_every_operator() {
    same(
        "x = a.b * c[i] + f(d);",
        "(def x (binary + (binary * (path (name a) b) (index (name c) (name i))) (call (name f) (arg (name d)))))",
    );
    same(
        "x = constant f(a) * b;",
        "(def x (binary * (constant (call (name f) (arg (name a)))) (name b)))",
    );
}

// ---- a negative literal -------------------------------------------------------------

#[test]
fn a_minus_right_before_a_number_where_an_operand_starts_is_its_sign() {
    same("a = -1;", "(def a (number -1))");
    same("a = -007;", "(def a (number -007))");
    same(
        "a = f(-1, n = -2);",
        "(def a (call (name f) (arg (number -1)) (arg n (number -2))))",
    );
    same("a = [-1, -2];", "(def a (list (number -1) (number -2)))");
    same("a = [-1; 4];", "(def a (repeat (number -1) (number 4)))");
    same(
        &in_block("-1"),
        "(def f (lambda (body (block (tail (number -1))))))",
    );
    same("a = -1 + 2;", "(def a (binary + (number -1) (number 2)))");
}

#[test]
fn a_minus_after_an_operand_is_the_difference() {
    let difference = "(def a (binary - (name x) (number 1)))";
    same("a = x - 1;", difference);
    same("a = x -1;", difference);
    same("a = x-1;", difference);
    same("a = x- 1;", difference);
    // The right side of a difference starts an operand.
    same("a = x - -1;", "(def a (binary - (name x) (number -1)))");
    same("a = x--1;", "(def a (binary - (name x) (number -1)))");
    same("a = 0 -1;", "(def a (binary - (number 0) (number 1)))");
    same(
        &in_block("y = x; y -1"),
        "(def f (lambda (body (block (let (name y) (name x)) (tail (binary - (name y) (number 1)))))))",
    );
}

#[test]
fn there_is_no_unary_minus() {
    let message = "found `-`, expected an expression";
    syntax("a = - 1;", message);
    syntax("a = -x;", message);
    syntax("a = -{ 1 };", message);
    syntax("a = --1;", message);
    syntax("a = -ghost T;", message);
}
