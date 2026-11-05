//! The two robustness tests of the parser.
//!
//! The first cuts every file of the repository at every token boundary and
//! parses each prefix. The second parses 2,000 texts of tokens drawn from a
//! fixed seed. Neither may panic, and each parse has to return. This is what
//! keeps a truncated or hostile file from taking the compiler down.

mod support;

use std::path::PathBuf;

use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_syntax::token::TokenKind;

/// The seed of the generator. It never changes, so two runs feed the parser
/// the same 2,000 texts.
const SEED: u32 = 0x4c_55_53_00;

/// How many texts the second test makes.
const TEXTS: usize = 2000;

/// Some file has a cut to try: the test of each file parses its own.
fn no_cut_of_any_file_makes_the_parser_panic() {
    let cuts: usize = every_file()
        .iter()
        .map(|path| boundaries(&support::read_text(path)).len())
        .sum();
    assert!(cuts > 0, "no cut was tried");
}

/// No cut of one file makes the parser panic.
fn no_cut_makes_the_parser_panic(path: PathBuf) {
    let mut interner = Interner::new();
    let text = support::read_text(&path);
    for at in boundaries(&text) {
        let Some(prefix) = text.get(..at) else {
            continue;
        };
        let _ = parse(FileId::new(0), prefix, &mut interner);
    }
}

fn no_text_of_random_tokens_makes_the_parser_panic() {
    let table = table();
    let mut random = Random::new(SEED);
    let mut interner = Interner::new();
    for _ in 0..TEXTS {
        let text = text_of(&mut random, &table);
        let _ = parse(FileId::new(0), &text, &mut interner);
    }
}

/// Every `.lus` file of the repository and of the syntax suite.
fn every_file() -> Vec<PathBuf> {
    let root = lus_testkit::repo_root();
    let mut files = support::lus_files(&root.join("std"));
    files.extend(support::lus_files(&root.join("examples")));
    files.extend(support::lus_files(&root.join("compiler/tests/syntax")));
    files
}

/// Every offset where a token starts or ends, with 0 and the end of the text,
/// in order and without a repeat. Cutting anywhere else would split a token
/// and say nothing about the parser.
fn boundaries(text: &str) -> Vec<usize> {
    let (tokens, _) = lex(FileId::new(0), text);
    let mut cuts = vec![0, text.len()];
    for token in &tokens {
        cuts.push(token.span.start as usize);
        cuts.push(token.span.end as usize);
    }
    cuts.sort_unstable();
    cuts.dedup();
    cuts
}

/// A linear congruential generator, so that the texts are the same on every
/// machine and in every run. The constants are the ones of Numerical Recipes.
struct Random(u32);

impl Random {
    /// The generator that starts at `seed`.
    fn new(seed: u32) -> Self {
        Random(seed)
    }

    /// The next number of the sequence.
    fn step(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        self.0
    }

    /// A number below `bound`. The low bits of such a generator are the weak
    /// ones, so the high ones are what is used.
    fn below(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.step() >> 8) as usize % bound
    }
}

/// The words a text is made of: every token that is written one way, and then
/// names, numbers and strings, which are the kinds that are written many.
fn table() -> Vec<&'static str> {
    let mut words: Vec<&'static str> = TokenKind::ALL
        .iter()
        .filter_map(|kind| kind.spelling())
        .collect();
    words.extend(["x", "foo", "Natural", "Host", "a1"]);
    words.extend(["0", "1", "2", "256", "18446744073709551616"]);
    words.extend(["\"\"", "\"hi\"", "\"a\\n\""]);
    words
}

/// One text: a few words of the table with a space between them, so that two
/// of them never join into a third token.
fn text_of(random: &mut Random, table: &[&str]) -> String {
    let count = 1 + random.below(40);
    let mut out = String::new();
    for _ in 0..count {
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(table.get(random.below(table.len())).copied().unwrap_or("x"));
    }
    out
}

// ---- The logic above, which runs without a parser --------------------------

fn a_boundary_is_the_start_or_the_end_of_a_token() {
    // `x = 1;` has boundaries at 0, 1, 2, 3, 4, 5, 6.
    assert_eq!(boundaries("x = 1;"), vec![0, 1, 2, 3, 4, 5, 6]);
    // White space is no token, so there is no boundary inside the gap.
    assert_eq!(boundaries("ab   cd"), vec![0, 2, 5, 7]);
}

fn an_empty_text_has_one_boundary() {
    assert_eq!(boundaries(""), vec![0]);
}

fn every_cut_of_a_text_is_inside_it() {
    let text = "natural_sum = function (a: Natural) -> Natural { a };";
    for at in boundaries(text) {
        assert!(text.get(..at).is_some(), "the cut at {at} splits a token");
    }
}

fn the_generator_gives_the_same_texts_for_its_seed() {
    let table = table();
    let first = texts(20);
    let second = texts(20);
    assert_eq!(first, second);
    assert_eq!(first.len(), 20);
    assert!(!table.is_empty());
    // A generator that gave one text over and over would pass the test above.
    let kinds: std::collections::BTreeSet<&String> = first.iter().collect();
    assert!(kinds.len() > 10, "{first:?}");
}

fn the_table_holds_every_spelling_and_the_open_kinds() {
    let table = table();
    for kind in TokenKind::ALL {
        let Some(spelling) = kind.spelling() else {
            continue;
        };
        assert!(table.contains(&spelling), "{kind:?} is not in the table");
    }
    assert!(table.contains(&"foo"), "no name in the table");
    assert!(table.contains(&"256"), "no number in the table");
    assert!(table.contains(&"\"hi\""), "no string in the table");
}

fn a_generated_text_lexes_to_the_tokens_it_was_made_of() {
    // The words are separated by a space, so no two of them join.
    let mut random = Random::new(SEED);
    let table = table();
    let text = text_of(&mut random, &table);
    let (tokens, _) = lex(FileId::new(0), &text);
    let words = text.split(' ').count();
    assert_eq!(tokens.len(), words + 1, "{text}");
}

/// The first `count` texts of the seed, for the tests above.
fn texts(count: usize) -> Vec<String> {
    let table = table();
    let mut random = Random::new(SEED);
    (0..count).map(|_| text_of(&mut random, &table)).collect()
}

/// One test for each file, named
/// `no_cut_of_any_file_makes_the_parser_panic::<file>`, beside the tests of
/// their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "no_cut_of_any_file_makes_the_parser_panic",
            no_cut_of_any_file_makes_the_parser_panic,
        ),
        support::plain(
            "no_text_of_random_tokens_makes_the_parser_panic",
            no_text_of_random_tokens_makes_the_parser_panic,
        ),
        support::plain(
            "a_boundary_is_the_start_or_the_end_of_a_token",
            a_boundary_is_the_start_or_the_end_of_a_token,
        ),
        support::plain(
            "an_empty_text_has_one_boundary",
            an_empty_text_has_one_boundary,
        ),
        support::plain(
            "every_cut_of_a_text_is_inside_it",
            every_cut_of_a_text_is_inside_it,
        ),
        support::plain(
            "the_generator_gives_the_same_texts_for_its_seed",
            the_generator_gives_the_same_texts_for_its_seed,
        ),
        support::plain(
            "the_table_holds_every_spelling_and_the_open_kinds",
            the_table_holds_every_spelling_and_the_open_kinds,
        ),
        support::plain(
            "a_generated_text_lexes_to_the_tokens_it_was_made_of",
            a_generated_text_lexes_to_the_tokens_it_was_made_of,
        ),
    ];
    let files = every_file()
        .into_iter()
        .map(|path| (support::relative(&path), path))
        .collect();
    trials.extend(support::each(
        "no_cut_of_any_file_makes_the_parser_panic",
        files,
        no_cut_makes_the_parser_panic,
    ));
    support::run(trials)
}
