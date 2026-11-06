//! What the parser of `lang.md` 2.1 does after an error: the recovery of a
//! statement, of a constructor and of nesting that is too deep, and the tree
//! it leaves.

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
    let flat = printed.split_whitespace().collect::<Vec<_>>().join(" ");
    (flat, diags)
}

/// The codes that came out, in order.
fn codes(source: &str) -> Vec<u16> {
    run(source).1.iter().map(|diag| diag.code.0).collect()
}

/// The 1-based line of each diagnostic, in order.
fn lines(source: &str) -> Vec<usize> {
    run(source)
        .1
        .iter()
        .map(|diag| {
            let before = source.get(..diag.loc.span.start as usize).unwrap_or("");
            before.matches('\n').count() + 1
        })
        .collect()
}

// ---- a statement costs itself -------------------------------------------------

#[test]
fn a_bad_list_costs_its_statement_only() {
    let source = &lus_testkit::program!("a_bad_list_costs_its_statement_only");
    let (tree, diags) = run(source);
    assert_eq!(codes(source), vec![1, 1, 1], "{diags:?}");
    assert_eq!(lines(source), vec![2, 3, 4]);
    assert_eq!(
        tree,
        "(def f (lambda (body (block (error) (error) (error) (let (name h) (number 1)) (tail (name h))))))"
    );
}

#[test]
fn a_bad_array_or_list_pattern_costs_its_statement_only() {
    let source = &lus_testkit::program!("a_bad_array_or_list_pattern_costs_its_statement_only");
    let (tree, _) = run(source);
    assert_eq!(codes(source), vec![1, 1, 1]);
    assert_eq!(lines(source), vec![2, 3, 4]);
    assert_eq!(
        tree,
        "(def f (lambda (body (block (error) (error) (error) (let (name c) (number 1))))))"
    );
}

#[test]
fn a_binding_that_is_last_with_no_semicolon_leaves_the_block() {
    let source =
        &lus_testkit::program!("a_binding_that_is_last_with_no_semicolon_leaves_the_block");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(
        tree,
        "(def a (function (binder y (type (name u64))) (result (name u64)) (body (block (error))))) (def b (number 1))"
    );
}

#[test]
fn two_bad_statements_in_a_block_leave_the_good_one_between_them() {
    let source =
        &lus_testkit::program!("two_bad_statements_in_a_block_leave_the_good_one_between_them");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 2, "{diags:?}");
    assert_eq!(lines(source), vec![2, 4]);
    assert_eq!(
        tree,
        "(def f (lambda (body (block (error) (expr (name good)) (error)))))"
    );
}

#[test]
fn a_statement_reports_one_error_only() {
    let source = &lus_testkit::program!("a_statement_reports_one_error_only");
    assert_eq!(codes(source), vec![1, 1]);
}

#[test]
fn the_old_spellings_cost_their_statements_only() {
    let source = &lus_testkit::program!("the_old_spellings_cost_their_statements_only");
    let (tree, _) = run(source);
    assert_eq!(codes(source), vec![5, 1]);
    assert_eq!(lines(source), vec![1, 2]);
    assert_eq!(tree, "(error) (error) (def y (number 1))");
}

#[test]
fn a_bad_branch_costs_the_statement_of_its_match() {
    let source = &lus_testkit::program!("a_bad_branch_costs_the_statement_of_its_match");
    let (tree, _) = run(source);
    assert_eq!(codes(source), vec![1]);
    assert_eq!(lines(source), vec![3]);
    assert_eq!(
        tree,
        "(def f (function (binder v (type (name T))) (body (block (error) (let (name b) (number 3))))))"
    );
}

// ---- recovery counts braces and brackets -------------------------------------------

#[test]
fn recovery_skips_a_semicolon_inside_brackets() {
    let source = &lus_testkit::program!("recovery_skips_a_semicolon_inside_brackets");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(tree, "(error) (def y (number 1))");
}

#[test]
fn recovery_skips_a_semicolon_inside_braces() {
    let source = &lus_testkit::program!("recovery_skips_a_semicolon_inside_braces");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(tree, "(error) (def y (number 1))");
}

#[test]
fn recovery_does_not_count_parentheses() {
    // No `;` is rightly inside parentheses with no brace or bracket between,
    // so the first `;` ends the bad statement and `g(b);` is parsed.
    let source = &lus_testkit::program!("recovery_does_not_count_parentheses");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(
        tree,
        "(def f (lambda (body (block (error) (expr (call (name g) (arg (name b))))))))"
    );
}

#[test]
fn a_brace_resets_the_count_of_brackets() {
    // The `[` that no `]` closes would hide every `;` after it; the `}` of the
    // block ends its count, so the next definition parses.
    let source = &lus_testkit::program!("a_brace_resets_the_count_of_brackets");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(lines(source), vec![2]);
    assert_eq!(
        tree,
        "(def second (function (binder a (type (name u64))) (result (name u64)) (body (block (error))))) (def third (number 1))"
    );
}

#[test]
fn a_brace_resets_the_count_at_the_top_level_too() {
    let source = &lus_testkit::program!("a_brace_resets_the_count_at_the_top_level_too");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(tree, "(error) (def y (number 1))");
}

// ---- a constructor costs itself -------------------------------------------------------

#[test]
fn a_semicolon_between_constructors_costs_the_next_one() {
    let source = &lus_testkit::program!("a_semicolon_between_constructors_costs_the_next_one");
    let (tree, diags) = run(source);
    assert_eq!(codes(source), vec![1, 1]);
    assert_eq!(lines(source), vec![2, 4]);
    assert!(
        diags
            .iter()
            .all(|diag| diag.message == "constructors are separated by `,`")
    );
    assert_eq!(
        tree,
        "(def Color (type_def (ctor_decl Red) (ctor_decl Blue))) (def x (number 1))"
    );
}

#[test]
fn a_bad_constructor_costs_that_constructor() {
    let source = &lus_testkit::program!("a_bad_constructor_costs_that_constructor");
    let (tree, diags) = run(source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(lines(source), vec![3]);
    assert_eq!(
        tree,
        "(def T (type_def (ctor_decl good) (ctor_decl other (fields (binder x (type (call (name Array) (arg (name u64)) (arg (number 4)))))))))"
    );
}

#[test]
fn a_type_that_never_closes_reports_at_the_end() {
    let (_, diags) = run(&lus_testkit::program!(
        "a_type_that_never_closes_reports_at_the_end"
    ));
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::SYNTAX_ERROR);
}

// ---- LUS0007 ---------------------------------------------------------------------------

#[test]
fn nesting_that_is_too_deep_is_reported_once_and_the_next_statement_parses() {
    for (open, close) in [("[", "]"), ("{", "}"), ("f(", ")"), ("(x = ", ")")] {
        let source = format!("x = {}1{};\ny = 2;\n", open.repeat(400), close.repeat(400));
        let (tree, diags) = run(&source);
        assert_eq!(diags.len(), 1, "{open}: {diags:?}");
        assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP, "{open}");
        assert!(tree.ends_with("(def y (number 2))"), "{open}: {tree}");
    }
}

#[test]
fn deep_prefixes_and_keywords_are_levels() {
    let source = format!("x = {}y{};\n", "[constant ".repeat(300), "]".repeat(300));
    assert_eq!(codes(&source), vec![7]);
    let source = format!("x = {}y{};\n", "match ".repeat(400), " { }".repeat(400));
    assert_eq!(codes(&source), vec![7]);
}

#[test]
fn deep_patterns_do_not_fill_the_stack() {
    let source = format!(
        "f = function () {{ {}a{} = b; }};\ng = 1;\n",
        ".Some(".repeat(400),
        ")".repeat(400)
    );
    let (tree, diags) = run(&source);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP);
    assert!(tree.ends_with("(def g (number 1))"), "{tree}");
    let source = format!(
        "f = function () {{ {}a{} = b; }};\n",
        "(x = ".repeat(400),
        ")".repeat(400)
    );
    assert_eq!(codes(&source), vec![7]);
}

#[test]
fn deep_nesting_that_is_allowed_gives_no_error() {
    let source = format!("x = {}1{};\n", "[".repeat(60), "]".repeat(60));
    assert!(codes(&source).is_empty(), "{source}");
    let source = format!("x = {}1{};\n", "{ ".repeat(60), " }".repeat(60));
    assert!(codes(&source).is_empty(), "{source}");
}

// ---- what the lexer leaves behind -----------------------------------------------------

#[test]
fn a_bad_character_or_an_open_string_keeps_no_error_of_the_parser() {
    assert_eq!(
        codes(&lus_testkit::program!(
            "a_bad_character_or_an_open_string_keeps_no_error_of_the_parser"
        )),
        vec![2]
    );
    assert_eq!(
        codes(&lus_testkit::program!(
            "a_bad_character_or_an_open_string_keeps_no_error_of_the_parser_2"
        )),
        vec![2]
    );
    let (tree, _) = run(&lus_testkit::program!(
        "a_bad_character_or_an_open_string_keeps_no_error_of_the_parser_3"
    ));
    assert_eq!(tree, "(error) (def y (number 3))");
}

#[test]
fn a_fat_arrow_is_an_ordinary_syntax_error() {
    let (_, diags) = run(&lus_testkit::program!(
        "a_fat_arrow_is_an_ordinary_syntax_error"
    ));
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, codes::SYNTAX_ERROR);
    assert_eq!(diags[0].message, "found `=>`, expected `;`");
}

#[test]
fn a_file_of_garbage_reports_and_ends() {
    for source in [
        "}",
        "}}};",
        ";",
        ",",
        ")",
        "]",
        "=",
        "= 1;",
        "x",
        "x =",
        "f = function",
        "{",
        "(",
        "[",
        "public",
        "public public",
        "external",
        ".",
        "..",
        "as",
        "else",
        "1 1 1",
        "* * *",
        "pointer",
        "mutable ->",
        "type",
        "loop",
        "match",
        "(public",
        "x = [;",
        "x = {;",
        "x = type {;",
    ] {
        let (_, diags) = run(source);
        assert!(!diags.is_empty(), "{source}");
    }
}

#[test]
fn a_long_chain_of_postfixes_or_of_operators_is_too_deep() {
    // The tree of a chain is as deep as the chain is long, so every walker of
    // it would recurse that deep: a step counts a level like a bracket.
    for (head, step, tail) in [
        ("x = a", ".a", ";\ny = 2;\n"),
        ("x = a", "(b)", ";\ny = 2;\n"),
        ("x = a", "[0]", ";\ny = 2;\n"),
        ("x = ", "a + ", "a;\ny = 2;\n"),
        ("x = ", "a / ", "a;\ny = 2;\n"),
    ] {
        let source = format!("{head}{}{tail}", step.repeat(100_000));
        let (tree, diags) = run(&source);
        assert_eq!(diags.len(), 1, "{step}: {diags:?}");
        assert_eq!(diags[0].code, codes::NESTING_TOO_DEEP, "{step}");
        assert!(tree.ends_with("(def y (number 2))"), "{step}: {tree}");
    }
}

#[test]
fn a_chain_that_fits_gives_no_error() {
    let source = format!("x = a{};\n", ".a".repeat(200));
    assert!(codes(&source).is_empty());
    let source = format!("x = {}a;\n", "a + ".repeat(200));
    assert!(codes(&source).is_empty());
}

#[test]
fn the_message_of_the_depth_says_what_counts() {
    let source = format!("x = a{};\n", ".a".repeat(1_000));
    let (_, diags) = run(&source);
    assert_eq!(
        diags[0].message,
        "the parser goes 256 levels deep: a bracket, a prefix, an operand, a step and an \
         operator each count one"
    );
}

#[test]
fn as_is_a_level() {
    // Somewhere below the limit a pattern fits bare and not with its `as`.
    // The level of the innermost pattern depends on what surrounds it, so
    // two places are tried: a binding, and a branch under a prefix.
    let places = [
        "f = function () { PAT = b; };\n",
        "f = function () { tracked match b { PAT { 0 } }; };\n",
    ];
    let tipped = places.iter().any(|place| {
        (1..200).any(|depth| {
            let pat = format!("{}x{}", ".A(".repeat(depth), ")".repeat(depth));
            let bare = place.replace("PAT", &pat);
            let named = bare.replace("x)", "x as y)");
            codes(&bare).is_empty() && codes(&named) == vec![7]
        })
    });
    assert!(tipped);
}

#[test]
fn a_bad_write_costs_its_statement_only() {
    let source = &lus_testkit::program!("a_bad_write_costs_its_statement_only");
    let (tree, diags) = run(source);
    assert_eq!(codes(source), vec![1, 1, 1], "{diags:?}");
    assert_eq!(lines(source), vec![2, 3, 5]);
    assert_eq!(
        tree,
        "(def f (lambda (body (block (error) (error) (error) (tail (name k))))))"
    );
}

#[test]
fn a_deref_chain_too_long_is_the_nesting_error() {
    let source = format!("a = x{};\nb = 1;\n", ".dereference".repeat(400));
    let (tree, diags) = run(&source);
    assert_eq!(codes(&source), vec![7], "{diags:?}");
    assert_eq!(tree, "(error) (def b (number 1))");
}
