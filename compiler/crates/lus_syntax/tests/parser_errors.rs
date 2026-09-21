//! What the parser reports, and what it does with what is left: the errors of
//! P4 to P13 and the recovery of P13.

use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

/// Parses `source` and gives its tree and its diagnostics.
fn run(source: &str) -> (String, Vec<Diagnostic>) {
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), source, &mut interner);
    (print_ast(&ast, source, &interner), diags)
}

/// The codes that came out, in order.
fn codes(source: &str) -> Vec<u16> {
    run(source).1.iter().map(|diag| diag.code.0).collect()
}

/// The one error `source` gives.
fn only_error(source: &str) -> Diagnostic {
    let (_, mut diags) = run(source);
    assert_eq!(diags.len(), 1, "{source}: {diags:?}");
    diags.remove(0)
}

/// The text of the data field `key`.
fn field<'a>(diag: &'a Diagnostic, key: &str) -> &'a str {
    for (name, value) in &diag.data {
        if *name == key
            && let Data::Str(text) = value
        {
            return text;
        }
    }
    ""
}

// ---- LUS0001 ---------------------------------------------------------------

#[test]
fn a_missing_semicolon_names_the_token_that_came_instead() {
    let diag = only_error("x = 1\ny = 2;\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found a name, expected `;`");
    assert_eq!(field(&diag, "found"), "a name");
    assert_eq!(diag.data.len(), 2);
    // At the token that came instead, which is `y` on the second line.
    assert_eq!(diag.loc.span.start, 6);
}

#[test]
fn a_missing_closing_parenthesis() {
    let diag = only_error("x = f(a;\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found `;`, expected `,` or `)`");
}

#[test]
fn a_missing_brace_at_the_end_of_the_file_is_one_error_there() {
    let source = "f = function () -> R {\n    a;\n";
    let diag = only_error(source);
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(field(&diag, "found"), "end of file");
    // P14: at the end of the last token, which is the `;`, and not at the end
    // of the text: the line end after it is on no line the file has.
    let end = u32::try_from(source.trim_end().len()).expect("a short text");
    assert_eq!(diag.loc.span.start, end);
    assert_eq!(diag.loc.span.end, end);
}

#[test]
fn a_comparison_does_not_chain() {
    let diag = only_error("x = a < b < c;\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "`<` and `==` do not chain");
    assert_eq!(field(&diag, "found"), "`<`");
    assert_eq!(diag.loc.span.start, 10);
}

#[test]
fn there_is_no_tuple_of_one() {
    // P14: the span of all three is the pair of parentheses.
    let diag = only_error("x = (a,);\n");
    assert_eq!(diag.message, "there is no tuple of one");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 8));
    let diag = only_error("x = (name: a);\n");
    assert_eq!(diag.message, "there is no tuple of one");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 13));
    let diag = only_error("f = function () -> R { (a,) = b; };\n");
    assert_eq!(diag.message, "there is no tuple of one");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (23, 27));
    let diag = only_error("f = function () -> R { (name: a) = b; };\n");
    assert_eq!(diag.message, "there is no tuple of one");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (23, 32));
}

#[test]
fn there_is_no_empty_tuple() {
    let diag = only_error("x = ();\n");
    assert_eq!(diag.message, "there is no empty tuple");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (4, 6));
    let diag = only_error("f = function () -> R { () = b; };\n");
    assert_eq!(diag.message, "there is no empty tuple");
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (23, 25));
}

#[test]
fn a_lambda_has_no_name() {
    let diag = only_error("x = function walk(a) { a; };\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(
        diag.message,
        "a function with a name declares its result: \
         write `-> T` after the `)`, or drop the name"
    );
    // A message of its own has `found` and no list of what could come there.
    assert_eq!(field(&diag, "found"), "a name");
    assert_eq!(diag.data.len(), 1);
    assert_eq!(diag.loc.span.start, 13);
}

#[test]
fn a_loop_says_how_it_ends() {
    let diag = only_error("f = function () -> R { loop go(a) { go(a); }; };\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(
        diag.message,
        "found `{`, expected `decreases` or `unbounded`"
    );
}

#[test]
fn a_path_is_no_pattern_in_a_branch() {
    let diag = only_error("f = function () -> R { match e { v.item => a, }; };\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(
        diag.message,
        "a path rebinds a field, which only a binding does"
    );
}

#[test]
fn a_path_is_no_pattern_in_a_lambda() {
    let diag = only_error("x = function (v.item) { a; };\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(
        diag.message,
        "a path rebinds a field, which only a binding does"
    );
}

#[test]
fn a_mark_is_one_or_a_star_and_nothing_else() {
    let diag = only_error("x = tuple (2 a: T);\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found a number, expected a binder");
    assert_eq!(diag.loc.span.start, 11);
}

#[test]
fn a_reserved_word_is_no_name() {
    let diag = only_error("match = 1;\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found `match`, expected a name");
}

#[test]
fn a_number_that_runs_into_a_name() {
    let diag = only_error("x = 12ab;\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found a name, expected `;`");
    assert_eq!(diag.loc.span.start, 6);
}

// ---- LUS0005 ---------------------------------------------------------------

#[test]
fn the_top_level_takes_no_pattern_binding_and_no_expression() {
    let diag = only_error("(a, b) = f(x);\n");
    assert_eq!(diag.code, codes::STATEMENT_NOT_ALLOWED);
    assert_eq!(
        diag.message,
        "a pattern binding is not allowed at the top level"
    );
    assert_eq!(field(&diag, "statement"), "a pattern binding");
    assert_eq!(field(&diag, "place"), "the top level");
    assert_eq!(diag.loc.span.start, 0);

    let diag = only_error("f(x);\n");
    assert_eq!(diag.code, codes::STATEMENT_NOT_ALLOWED);
    assert_eq!(field(&diag, "statement"), "an expression");
}

#[test]
fn a_block_takes_no_statement_of_the_top_level() {
    for (source, statement) in [
        ("f = function () -> R { pub a = 1; };", "`pub`"),
        ("f = function () -> R { extern a: T; };", "`extern`"),
        ("f = function () -> R { axiom a: T; };", "`axiom`"),
        ("f = function () -> R { import memory; };", "`import`"),
        (
            "f = function () -> R { a: T; };",
            "a declaration with no value",
        ),
    ] {
        let diag = only_error(source);
        assert_eq!(diag.code, codes::STATEMENT_NOT_ALLOWED, "{source}");
        assert_eq!(field(&diag, "statement"), statement, "{source}");
        assert_eq!(field(&diag, "place"), "a block", "{source}");
        assert_eq!(diag.loc.span.start, 23, "{source}");
    }
}

// ---- LUS0006 ---------------------------------------------------------------

#[test]
fn an_import_after_a_definition_is_reported_and_parsed() {
    let (tree, diags) = run("import a;\nx = 1;\nimport b;\n");
    assert_eq!(diags.len(), 1);
    let diag = &diags[0];
    assert_eq!(diag.code, codes::IMPORT_AFTER_DEFINITION);
    // P14: on the `import` word only, with a note at the statement before it.
    assert_eq!((diag.loc.span.start, diag.loc.span.end), (17, 23));
    assert_eq!(diag.notes.len(), 1);
    assert_eq!(diag.notes[0].loc.span.start, 10);
    assert_eq!(tree, "(import a)\n(def x\n  (number 1))\n(import b)\n");
}

// ---- LUS0007 ---------------------------------------------------------------

#[test]
fn nesting_that_is_too_deep_is_reported_once() {
    let depth = 400;
    let source = format!("x = {}1{};\n", "(".repeat(depth), ")".repeat(depth));
    let (_, diags) = run(&source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP);
    assert!(diags[0].data.is_empty());
}

#[test]
fn deep_nesting_that_is_allowed_gives_no_error() {
    // The parser counts one level for the expression and one for the pattern
    // or the block inside it, so a hundred parentheses are well inside.
    let source = format!("x = {}1{};\n", "(".repeat(100), ")".repeat(100));
    assert!(codes(&source).is_empty(), "{source}");
}

#[test]
fn deep_blocks_do_not_fill_the_stack() {
    let depth = 400;
    let source = format!("x = {}a;{};\n", "{".repeat(depth), "}".repeat(depth));
    let (_, diags) = run(&source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP);
}

#[test]
fn deep_patterns_do_not_fill_the_stack() {
    let depth = 400;
    let source = format!(
        "f = function () -> R {{ {}a{} = b; }};\n",
        "some(".repeat(depth),
        ")".repeat(depth)
    );
    let (_, diags) = run(&source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP);
}

// ---- P13: recovery ---------------------------------------------------------

#[test]
fn two_bad_statements_in_a_block_leave_the_good_one_between_them() {
    let source = "f = function () -> R {\n    a b;\n    good;\n    c d;\n};\n";
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 2, "{diags:?}");
    assert_eq!(diags[0].loc.span.start, 29);
    assert_eq!(diags[1].loc.span.start, 48);
    assert_eq!(
        tree,
        "(def f\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (error)\n\
         \x20       (expr\n\
         \x20         (name good))\n\
         \x20       (error)))))\n"
    );
}

#[test]
fn a_statement_reports_one_error_only() {
    // Three things are wrong in the first statement and one in the second.
    let source = "x = f(a b, c d) e;\ny = 1;\nz = g(h i;\n";
    assert_eq!(codes(source), vec![1, 1]);
}

#[test]
fn recovery_skips_a_semicolon_that_is_inside_brackets() {
    let source = "x = f(a { b; c } d);\ny = 1;\n";
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(tree, "(error)\n(def y\n  (number 1))\n");
}

#[test]
fn recovery_does_not_count_parentheses() {
    // P13: no `;` is rightly inside parentheses without a brace between, so
    // the first `;` ends the bad statement and `g(b);` is parsed.
    let source = "f = function () -> R {\n    f(a; g(b);\n};\n";
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(
        tree,
        "(def f\n\
         \x20 (function\n\
         \x20   (result\n\
         \x20     (name R))\n\
         \x20   (body\n\
         \x20     (block\n\
         \x20       (error)\n\
         \x20       (expr\n\
         \x20         (call\n\
         \x20           (name g)\n\
         \x20           (arg\n\
         \x20             (name b))))))))\n"
    );
}

#[test]
fn a_type_body_expects_a_constructor() {
    let diag = only_error("T = type { 1; A; };\n");
    assert_eq!(diag.code, codes::SYNTAX_ERROR);
    assert_eq!(diag.message, "found a number, expected a constructor");
    assert_eq!(diag.loc.span.start, 11);
}

#[test]
fn a_bad_constructor_costs_one_constructor() {
    let source = "T = type {\n    good;\n    bad(a b);\n    other;\n};\n";
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(
        tree,
        "(def T\n\
         \x20 (type_def\n\
         \x20   (ctor_decl good)\n\
         \x20   (ctor_decl other)))\n"
    );
}

#[test]
fn a_file_of_garbage_reports_and_ends() {
    for source in [
        "}",
        "}}};",
        ";",
        ",",
        ")",
        "=",
        "= 1;",
        "x",
        "x =",
        "f = function",
        "{",
        "(",
    ] {
        let (_, diags) = run(source);
        assert!(!diags.is_empty(), "{source}");
    }
}

// ---- what the lexer leaves behind ------------------------------------------

#[test]
fn a_bad_escape_leaves_a_string_the_parser_reads() {
    // The token is a string like any other, so the parser reads the statement
    // and has nothing to add.
    assert_eq!(codes("x = \"a\\q\";\n"), vec![4]);
}

#[test]
fn a_bad_character_or_an_open_string_keeps_no_error_of_the_parser() {
    // P14: the `Error` token and the open string break the statement around
    // them, and one cause gets one error.
    assert_eq!(codes("x = 1 \u{00a7} 2;\n"), vec![2]);
    assert_eq!(codes("x = \"not closed\ny = 1;\n"), vec![3]);
    // The tree is still built: the statement that follows is there.
    let (tree, _) = run("x = 1 \u{00a7} 2;\ny = 3;\n");
    assert_eq!(tree, "(error)\n(def y\n  (number 3))\n");
}

#[test]
fn an_unknown_escape_and_a_syntax_error_are_two_causes() {
    // P14: a string with a bad escape is still one whole token, so it silences
    // nothing. Both errors come out, each at its own place.
    let source = "x = \"a\\q\";\ny = (b,);\n";
    let (tree, diags) = run(source);
    assert_eq!(codes(source), vec![4, 1]);
    // The escape is on the first line and the tuple of one on the second, so
    // what `parse` gives is already in the order of the positions.
    assert_eq!(diags[0].loc.span.start, 6);
    assert_eq!(diags[1].loc.span.start, 15);
    // The first statement is whole: only the second one failed.
    assert_eq!(tree, "(def x\n  (str \"a\\q\"))\n(error)\n");

    // The other way round, the lexer still speaks first: `parse` puts its
    // errors in front and `lus_diag::sort` is what orders them by position.
    assert_eq!(codes("x = (b,);\ny = \"a\\q\";\n"), vec![4, 1]);
}
