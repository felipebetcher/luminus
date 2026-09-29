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

// ---- rule 1: a mark ---------------------------------------------------------

#[test]
fn a_mark_before_each_token_that_takes_one() {
    same("a = 0 x;", "(def a (mark 0 (name x)))");
    same("a = 1 Type;", "(def a (mark 1 (type)))");
    same(
        "a = * type { A };",
        "(def a (mark * (type_def (ctor_decl A))))",
    );
    same("a = 0 function ();", "(def a (mark 0 (function)))");
    same(
        "a = 1 (x: T, y: T);",
        "(def a (mark 1 (tuple_type (binder x (type (name T))) (binder y (type (name T))))))",
    );
    same(
        "a = * [T; n];",
        "(def a (mark * (repeat (name T) (name n))))",
    );
    same("a = 1 ref x;", "(def a (mark 1 (ref (name x))))");
    same("a = 1 mut x;", "(def a (mark 1 (mut (name x))))");
    same("a = 0 const x;", "(def a (mark 0 (const (name x))))");
    same("a = * Self;", "(def a (mark * (self_type)))");
}

#[test]
fn a_mark_runs_into_the_name_after_it() {
    // `1ab` is a mark on `ab`: the checker, not the parser, refuses it.
    same("a = 1ab;", "(def a (mark 1 (name ab)))");
}

#[test]
fn a_number_before_any_other_token_is_a_number() {
    same("a = 0;", "(def a (number 0))");
    same("a = 1 + x;", "(def a (binary + (number 1) (name x)))");
    same(
        "a = f(1, 0);",
        "(def a (call (name f) (arg (number 1)) (arg (number 0))))",
    );
    same("a = 1 < self;", "(def a (binary < (number 1) (self_fn)))");
    // Only `0` and `1` are marks: `2` is a number, and a name after it is
    // the error.
    syntax("a = 2 x;", "found `x`, expected `;`");
    syntax("a = 10 x;", "found `x`, expected `;`");
}

#[test]
fn a_star_that_is_no_mark_is_an_error() {
    syntax("a = * 4;", "found `*`, expected an expression");
    syntax("a = * .A;", "found `*`, expected an expression");
    syntax("a = x * y;", "found `*`, expected `;`");
}

// ---- rule 2: the order of the prefixes --------------------------------------

#[test]
fn the_prefixes_come_in_their_order() {
    same(
        "a = 1 ref const x;",
        "(def a (mark 1 (ref (const (name x)))))",
    );
    same(
        "a = * mut const x;",
        "(def a (mark * (mut (const (name x)))))",
    );
}

#[test]
fn a_prefix_out_of_order_says_the_order() {
    syntax("a = const ref x;", "write `ref const e`");
    syntax("a = const mut x;", "write `mut const e`");
    syntax("a = ref 1 x;", "write `1 ref e`");
    syntax("a = const 0 x;", "write `0 const e`");
}

#[test]
fn a_prefix_written_twice_is_an_ordinary_error() {
    syntax(
        "a = ref ref x;",
        "found `ref`, expected `const` or an expression",
    );
    syntax(
        "a = mut ref x;",
        "found `ref`, expected `const` or an expression",
    );
    syntax(
        "a = const const x;",
        "found `const`, expected an expression",
    );
    // A mark before a number is no mark, so two marks never meet.
    syntax("a = 1 0 x;", "found `0`, expected `;`");
}

#[test]
fn a_prefix_binds_looser_than_a_postfix_and_tighter_than_an_operator() {
    same(
        "a = ref x.f[i];",
        "(def a (ref (index (path (name x) f) (name i))))",
    );
    same(
        "a = const f(x) + y;",
        "(def a (binary + (const (call (name f) (arg (name x)))) (name y)))",
    );
    same(
        "a = x + ref y;",
        "(def a (binary + (name x) (ref (name y))))",
    );
}

// ---- rule 3: `mut X -> Y` -----------------------------------------------------

#[test]
fn an_arrow_after_mut_belongs_to_the_mut() {
    same("a = mut x -> y;", "(def a (mut (name x) (to (name y))))");
    same(
        "a = mut v -> Vec(T).x;",
        "(def a (mut (name v) (to (path (call (name Vec) (arg (name T))) x))))",
    );
}

#[test]
fn the_arrow_of_a_function_follows_its_parenthesis() {
    same(
        "F = function (v: mut X) -> R;",
        "(def F (function (binder v (type (mut (name X)))) (result (name R))))",
    );
    same(
        "F = function (v: mut X -> Y) -> R;",
        "(def F (function (binder v (type (mut (name X) (to (name Y))))) (result (name R))))",
    );
}

#[test]
fn an_arrow_after_any_other_prefix_is_an_error() {
    syntax("a = ref x -> y;", "found `->`, expected `;`");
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
fn a_list_of_one_bare_entry_or_none_is_an_error() {
    syntax(
        "a = (x);",
        "a list of one entry is not a value: write `{ x }`",
    );
    syntax(
        "a = (x,);",
        "a list of one entry is not a value: write `{ x }`",
    );
    syntax("a = ();", "there is no empty tuple");
}

#[test]
fn the_error_of_a_list_covers_its_parentheses() {
    let diag = only_error("a = (x);");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 7));
    let diag = only_error("a = ();");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 6));
}

#[test]
fn a_tuple_pattern_has_two_fields_or_one_by_name() {
    same(
        &in_block("(a, b) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat (name a)) (field_pat (name b))) (name p))))))",
    );
    same(
        &in_block("(x = a) = p;"),
        "(def f (lambda (body (block (let (tuple (field_pat x (name a))) (name p))))))",
    );
    syntax(
        &in_block("(a) = p;"),
        "no pattern of one entry: write the pattern bare",
    );
    syntax(
        &in_block("(a,) = p;"),
        "no pattern of one entry: write the pattern bare",
    );
    syntax(&in_block("() = p;"), "there is no empty tuple");
}

#[test]
fn a_path_is_a_pattern_only_as_the_whole_of_a_binding() {
    same(
        &in_block("a.b[i] = x;"),
        "(def f (lambda (body (block (let (path a b (index (name i))) (name x))))))",
    );
    syntax(
        &in_block("(a.b, c) = x;"),
        "a path is not a pattern: a write is `mut x.f = e`",
    );
    syntax(
        &in_block("(c, a[0]) = x;"),
        "a path is not a pattern: a write is `mut x.f = e`",
    );
    syntax(
        &in_block(".Some(a.b) = x;"),
        "a path is not a pattern: a write is `mut x.f = e`",
    );
    syntax(
        "f = match x { a.b { 1 } };",
        "a path is not a pattern: a write is `mut x.f = e`",
    );
    syntax(
        "f = function (a.b) { 1 };",
        "a path is not a pattern: a write is `mut x.f = e`",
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
    let message = "`[a, ..rest]` is not a pattern: write `.Cons(a, rest)`";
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
    not_allowed(&in_block("pub x = 1;"), "`pub` is not allowed in a block");
    not_allowed(
        &in_block("pub x: T = 1;"),
        "`pub` is not allowed in a block",
    );
    not_allowed(
        &in_block("extern x: T;"),
        "`extern` is not allowed in a block",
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
    same(
        &in_block("x.f = e;"),
        "(def f (lambda (body (block (let (path x f) (name e))))))",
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
    same("a = match ref v { };", "(def a (match (ref (name v))))");
    same(
        "a = match mut v.x { };",
        "(def a (match (mut (path (name v) x))))",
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
        "a = type { pub A, B(x: T): Self, };",
        "(def a (type_def (ctor_decl (pub) A) (ctor_decl B (fields (binder x (type (name T)))) (type (self_type)))))",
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

// ---- rule 15: `pub` -----------------------------------------------------------------

#[test]
fn pub_stands_before_each_entry_of_a_module_pattern() {
    same(
        "(pub a, pub b = c) = m;",
        "(let (tuple (field_pat (pub) (name a)) (field_pat (pub) b (name c))) (name m))",
    );
    syntax("pub (a, b) = m;", "`pub` goes before each name");
}

#[test]
fn pub_below_the_top_level_is_not_allowed() {
    let message = "`pub` in a pattern is not allowed below the top level";
    not_allowed(&in_block("(pub a, b) = m;"), message);
    not_allowed("a = match v { .A(pub x) { x } };", message);
    not_allowed("((pub a, b), c) = m;", message);
    not_allowed("a = function (pub x) { x };", message);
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

#[test]
fn the_comparisons_do_not_chain() {
    syntax("x = a < b < c;", "`<` and `==` do not chain");
    syntax("x = a == b < c;", "`<` and `==` do not chain");
    same(
        "x = a < b + c / d - e;",
        "(def x (binary < (name a) (binary - (binary + (name b) (binary / (name c) (name d))) (name e))))",
    );
}

// ---- more cases of rules 1, 3, 5, 8, 15 and 17 -----------------------------------

#[test]
fn a_number_before_a_token_that_takes_no_mark_is_a_number() {
    syntax("a = 0 self;", "found `self`, expected `;`");
    syntax("a = 0 _;", "found `_`, expected `;`");
    syntax("a = 0 { x };", "found `{`, expected `;`");
    syntax("a = 0 \"s\";", "found a string, expected `;`");
    syntax("a = 0 match x { };", "found `match`, expected `;`");
    same("a = 0 .A;", "(def a (path (number 0) A))");
}

#[test]
fn the_type_after_the_arrow_of_mut_is_an_operand() {
    syntax("a = mut a -> b -> c;", "found `->`, expected `;`");
    syntax("a = mut a -> ref b;", "found `ref`, expected an expression");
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
        "f = function () { extern x: T };",
        "`extern` is not allowed in a block",
    );
    not_allowed(
        "f = function () { pub x };",
        "`pub` is not allowed in a block",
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
        "(pub _, c) = m;",
        "(pub .A(x), c) = m;",
        "(pub (a, b), c) = m;",
    ] {
        syntax(source, "`pub` goes before each name");
    }
    let (_, diags) = run("(pub _, pub .A(x), pub (a, b), c) = m;");
    let starts: Vec<u32> = diags.iter().map(|diag| diag.loc.span.start).collect();
    assert_eq!(starts, vec![1, 8, 19]);
    assert!(
        diags
            .iter()
            .all(|diag| diag.message == "`pub` goes before each name")
    );
    same(
        "(pub a as b, c) = m;",
        "(let (tuple (field_pat (pub) (as b (name a))) (field_pat (name c))) (name m))",
    );
}

#[test]
fn a_bracket_at_the_top_level_gives_the_message_of_a_list_pattern() {
    syntax(
        "[a] = m;",
        "`[a, ..rest]` is not a pattern: write `.Cons(a, rest)`",
    );
    not_allowed("[a];", "an expression is not allowed at the top level");
}

// ---- the grammar of places: the differences of `lang.md` 2.1 -------------------------

#[test]
fn place_words_are_reserved() {
    // 1. `Const`, `Ref`, `Mut` and `deref` are reserved words.
    let message = "found `deref`, expected a statement";
    syntax("deref = 1;", message);
    syntax("Const = 1;", "found `Const`, expected a statement");
    syntax("Ref = 1;", "found `Ref`, expected a statement");
    syntax("Mut = 1;", "found `Mut`, expected a statement");
    syntax("a = f(Mut = 1);", "found `=`, expected an expression");
    syntax(
        "a = type { A(deref: T) };",
        "found `deref`, expected a name",
    );
    syntax(
        "a = function (deref: u64);",
        "found `deref`, expected a pattern",
    );
    // The near words are names.
    same("Refs = 1;", "(def Refs (number 1))");
    same("derefs = Mutt;", "(def derefs (name Mutt))");
}

#[test]
fn a_lend_type_is_a_primary_that_takes_an_operand() {
    // 2. `Ref operand`, `Mut operand [-> operand]`, `Const operand`.
    same("a = Ref T;", "(def a (Ref (name T)))");
    same("a = Mut T;", "(def a (Mut (name T)))");
    same("a = Const T;", "(def a (Const (name T)))");
    same(
        "a = Ref buf.rows[i];",
        "(def a (Ref (index (path (name buf) rows) (name i))))",
    );
    same(
        "a = Ref f(x).deref;",
        "(def a (Ref (deref (call (name f) (arg (name x))))))",
    );
    same(
        "a = Mut Vec(T) -> Vec(T);",
        "(def a (Mut (call (name Vec) (arg (name T))) (to (call (name Vec) (arg (name T))))))",
    );
}

#[test]
fn lend_types_nest() {
    same("a = Ref Const Str;", "(def a (Ref (Const (name Str))))");
    same("a = Const Ref T;", "(def a (Const (Ref (name T))))");
    same("a = Ref Ref T;", "(def a (Ref (Ref (name T))))");
    same("a = 0 Ref Str;", "(def a (mark 0 (Ref (name Str))))");
    same("a = Mut Const T;", "(def a (Mut (Const (name T))))");
}

#[test]
fn an_arrow_after_a_mut_type_and_its_operand_belongs_to_it() {
    same(
        "a = function (v: Mut T -> U) -> V;",
        "(def a (function (binder v (type (Mut (name T) (to (name U))))) (result (name V))))",
    );
    // The `->` of a function type follows its `)`, so a `Mut` in the result
    // takes the next one.
    same(
        "a = function (x: T) -> Mut A -> B;",
        "(def a (function (binder x (type (name T))) (result (Mut (name A) (to (name B))))))",
    );
    // `Ref` and `Const` take no arrow.
    syntax("a = Ref T -> U;", "found `->`, expected `;`");
    syntax("a = Const T -> U;", "found `->`, expected `;`");
    syntax("a = Mut T ->;", "found `;`, expected an expression");
}

#[test]
fn a_lend_type_needs_an_operand() {
    syntax("a = Ref;", "found `;`, expected an expression");
    syntax("a = Mut;", "found `;`, expected an expression");
    syntax("a = Const ;", "found `;`, expected an expression");
    syntax("a = Ref -> T;", "found `->`, expected an expression");
}

#[test]
fn a_mark_goes_before_a_lend_type_and_no_longer_before_the_old_openers_only() {
    // 3. A mark before `Ref`, `Mut` and `Const`.
    same("a = 1 Ref T;", "(def a (mark 1 (Ref (name T))))");
    same("a = * Mut T;", "(def a (mark * (Mut (name T))))");
    same("a = 0 Const T;", "(def a (mark 0 (Const (name T))))");
    // A number before a name that is a lend word of the old kind is still
    // read as it was, until the library moves.
    same("a = 1 ref x;", "(def a (mark 1 (ref (name x))))");
    same(
        "a = 0 [T; n];",
        "(def a (mark 0 (repeat (name T) (name n))))",
    );
    // A number before a token that takes no mark stays a number.
    same(
        "a = 1 + Ref T;",
        "(def a (binary + (number 1) (Ref (name T))))",
    );
}

#[test]
fn deref_is_a_step_after_an_operand() {
    // 4. `.deref`, a postfix.
    same("a = p.deref;", "(def a (deref (name p)))");
    same(
        "a = p.deref.f[i];",
        "(def a (index (path (deref (name p)) f) (name i)))",
    );
    same(
        "a = f(x).deref;",
        "(def a (deref (call (name f) (arg (name x)))))",
    );
    same("a = p.deref.deref;", "(def a (deref (deref (name p))))");
    // `.val` is an ordinary field again.
    same("a = p.val;", "(def a (path (name p) val))");
    // No postfix after a primary that ends in `}`, `.deref` included.
    syntax("a = { x }.deref;", "found `.`, expected `;`");
}

#[test]
fn a_write_is_a_statement_of_its_own() {
    // 5. `mut name step* = expr ;`.
    same(
        &in_block("mut x = 1;"),
        "(def f (lambda (body (block (write (name x) (number 1))))))",
    );
    same(
        &in_block("mut x.f[i].deref.g = e;"),
        "(def f (lambda (body (block (write (path (deref (index (path (name x) f) (name i))) g) (name e))))))",
    );
    same(
        &in_block("mut w = ref y;"),
        "(def f (lambda (body (block (write (name w) (ref (name y)))))))",
    );
    // A statement that starts with `mut` and has no `=` is an expression.
    same(
        &in_block("mut x;"),
        "(def f (lambda (body (block (expr (mut (name x)))))))",
    );
    same(
        &in_block("mut x -> T;"),
        "(def f (lambda (body (block (expr (mut (name x) (to (name T))))))))",
    );
    // An `=` inside a bracket is a label of an argument, not a write.
    same(
        &in_block("f(mut x, n = 1);"),
        "(def f (lambda (body (block (expr (call (name f) (arg (mut (name x))) (arg n (number 1))))))))",
    );
}

#[test]
fn a_write_goes_to_a_path_and_to_a_block() {
    syntax(
        &in_block("mut g(x).f = 1;"),
        "a write goes to a path: a name and its steps",
    );
    syntax(&in_block("mut (x) = 1;"), "found `(`, expected a name");
    syntax(&in_block("mut x.f = 1"), "found `}`, expected `;`");
    syntax(
        &in_block("mut x.f = ;"),
        "found `;`, expected an expression",
    );
    not_allowed("mut x.f = 1;", "a write is not allowed at the top level");
}

#[test]
fn a_path_is_no_pattern_nested_in_another() {
    // 5. Nested in a tuple, a constructor or a branch.
    let message = "a path is not a pattern: a write is `mut x.f = e`";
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
    // `(e)` and `()` stay errors.
    syntax(
        "a = (e);",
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

#[test]
fn the_old_spellings_are_read_until_the_library_moves() {
    // A type `mut operand -> operand`, a write through a path pattern, a
    // mark before `[`, `ref`, `mut` and `const`.
    same("a = mut T -> U;", "(def a (mut (name T) (to (name U))))");
    same(
        &in_block("x.f = e;"),
        "(def f (lambda (body (block (let (path x f) (name e))))))",
    );
    same(
        "a = 1 [T; n];",
        "(def a (mark 1 (repeat (name T) (name n))))",
    );
    same("a = 1 mut x;", "(def a (mark 1 (mut (name x))))");
    same("a = 0 const x;", "(def a (mark 0 (const (name x))))");
}

#[test]
fn a_statement_that_starts_with_a_lend_type_is_an_expression() {
    same(
        &in_block("Ref T;"),
        "(def f (lambda (body (block (expr (Ref (name T)))))))",
    );
    not_allowed("Ref T;", "an expression is not allowed at the top level");
}

#[test]
fn nesting_of_a_lend_type_counts() {
    let mut source = String::from("a = ");
    for _ in 0..300 {
        source.push_str("Ref ");
    }
    source.push_str("T;");
    let diag = only_error(&source);
    assert_eq!(diag.code, codes::NESTING_TOO_DEEP);
}
