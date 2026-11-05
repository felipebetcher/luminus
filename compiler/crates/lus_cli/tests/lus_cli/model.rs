//! The tables of `model/README.md` held against `std/` and against the
//! proofs in `model/theories/`.
//!
//! An `external` of the library is a statement transcribed by hand into a
//! lemma of the model. This suite checks the transcription by name, never
//! by meaning:
//!
//! - every `external` of `std/` is in the first column of a row of a table
//!   whose first column is `Extern` (a qualified name such as `logical.make`
//!   stands for `make`), or in the paragraph of the names of its file, one
//!   that opens with `Names`, says `Names of ...:` or `The names:`, or names
//!   the externs of the checker with `The checker:`;
//! - every name in backquotes in the column `Lemma` of such a row is a
//!   declaration of the model: a lemma, a definition, a fixpoint, an
//!   instance, an inductive or a record, or a constructor or a field of one.
//!   `the same names` stands for the externs of the row. The column `File`,
//!   where the table has one, says where to look first;
//! - the text of each of those declarations, from its name to its proof, is
//!   the one recorded in `model/statements.txt`, by a hash. A statement that
//!   changed is a row to read again against its extern. `LUS_BLESS=1` writes
//!   the file again once it is.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};

/// One row of a table of the externs.
struct Row {
    /// The line of `README.md` it stands on, from 1.
    line: usize,
    /// The externs of its first column.
    externs: Vec<String>,
    /// The names of its column `Lemma`.
    lemmas: Vec<String>,
    /// The files of its column `File`, as they are written.
    files: Vec<String>,
}

/// One declaration of the model.
struct Declaration {
    /// The file, from `model/theories/`.
    file: String,
    /// Its text from its name to its proof, white space folded.
    statement: String,
}

#[test]
fn every_extern_of_the_library_has_a_row_in_the_model() {
    let (rows, names) = read_readme();
    let mut covered: BTreeSet<String> = names;
    for row in &rows {
        covered.extend(row.externs.iter().cloned());
    }
    for (name, file) in externs() {
        assert!(
            covered.contains(&name),
            "`{name}` of std/{file} is an external with no row in model/README.md: \
             a statement of the library has to have its lemma there, and a name its reading"
        );
    }
}

#[test]
fn every_declaration_a_row_names_is_in_the_model() {
    let (rows, _) = read_readme();
    let declarations = declarations();
    for row in &rows {
        for lemma in &row.lemmas {
            assert!(
                find(&declarations, lemma, &row.files).is_some(),
                "model/README.md:{} names `{lemma}`, which no file of model/theories declares",
                row.line
            );
        }
    }
}

#[test]
fn the_statements_the_rows_name_are_the_ones_recorded() {
    let (rows, _) = read_readme();
    let declarations = declarations();
    let mut recorded = BTreeSet::new();
    for row in &rows {
        for lemma in &row.lemmas {
            if let Some(found) = find(&declarations, lemma, &row.files) {
                recorded.insert((found.file.clone(), lemma.clone(), hash(&found.statement)));
            }
        }
    }
    let mut text = String::from(
        "# Each declaration of the model that a row of the tables of README.md\n\
         # names: its file, its name, and a hash of its text from its name to\n\
         # its proof. A line that changes is a row to read again against its\n\
         # external. compiler/crates/lus_cli/tests/model.rs checks it, and\n\
         # LUS_BLESS=1 writes it again.\n",
    );
    for (file, name, hash) in recorded {
        text.push_str(&format!("{file} {name} {hash:016x}\n"));
    }
    snapshot(&repo_root().join("model/statements.txt"), &text);
}

// ---- the library -----------------------------------------------------------------

/// Every `external` of `std/`, with the file it is in.
fn externs() -> Vec<(String, String)> {
    let dir = repo_root().join("std");
    let mut found = Vec::new();
    for path in files_under(&dir, "lus") {
        let text = read(&path);
        let file = relative(&dir, &path);
        for line in text.lines() {
            let rest = line.strip_prefix("public ").unwrap_or(line);
            if let Some(rest) = rest.strip_prefix("external ") {
                let name = identifier(rest);
                if !name.is_empty() {
                    found.push((name.to_string(), file.clone()));
                }
            }
        }
    }
    assert!(!found.is_empty(), "no external under {}", dir.display());
    found
}

// ---- the tables ---------------------------------------------------------------------

/// The rows of the tables of the externs, and every name the paragraphs of
/// the names list.
fn read_readme() -> (Vec<Row>, BTreeSet<String>) {
    let text = read(&repo_root().join("model/README.md"));
    let lines: Vec<&str> = text.lines().collect();
    let mut rows = Vec::new();
    let mut header: Option<Vec<String>> = None;
    for (at, line) in lines.iter().enumerate() {
        let Some(cells) = cells(line) else {
            header = None;
            continue;
        };
        let Some(columns) = &header else {
            header = Some(cells);
            continue;
        };
        if cells
            .iter()
            .all(|cell| cell.chars().all(|c| c == '-' || c == ':'))
        {
            continue;
        }
        if columns.first().map(String::as_str) != Some("Extern") {
            continue;
        }
        rows.push(row(at + 1, columns, &cells));
    }
    assert!(
        !rows.is_empty(),
        "model/README.md has no table of the externs"
    );
    (rows, names(&lines))
}

/// The cells of a line of a table, or `None` for a line that is none.
fn cells(line: &str) -> Option<Vec<String>> {
    let inner = line.trim().strip_prefix('|')?.strip_suffix('|')?;
    Some(
        inner
            .split('|')
            .map(|cell| cell.trim().to_string())
            .collect(),
    )
}

/// A row of a table whose columns are `columns`.
fn row(line: usize, columns: &[String], cells: &[String]) -> Row {
    let cell = |wanted: &dyn Fn(&str) -> bool| {
        columns
            .iter()
            .position(|column| wanted(column))
            .and_then(|at| cells.get(at))
            .map_or("", String::as_str)
    };
    let externs: Vec<String> = quoted(cells.first().map_or("", String::as_str))
        .into_iter()
        .filter_map(|name| name.rsplit('.').next().map(str::to_string))
        .collect();
    let lemma_cell = cell(&|column| column.starts_with("Lemma"));
    let mut lemmas: Vec<String> = quoted(lemma_cell)
        .into_iter()
        .filter(|name| !name.contains('.'))
        .collect();
    if lemma_cell.contains("the same names") {
        lemmas.extend(externs.iter().cloned());
    }
    let files = spans(cell(&|column| column == "File"));
    Row {
        line,
        externs,
        lemmas,
        files,
    }
}

/// Every name the paragraphs of the names list: a paragraph that opens with
/// `Names`, or that says `Names of ...:`, `The names:` or `The checker:`.
fn names(lines: &[&str]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for paragraph in lines.split(|line| line.trim().is_empty()) {
        let text = paragraph.join(" ");
        let lists = text.starts_with("Names")
            || text.contains(". Names of `")
            || text.contains("The names:")
            || text.contains("The checker:");
        if lists {
            found.extend(quoted(&text));
        }
    }
    found
}

/// The names in backquotes in a text: what each span starts with, an
/// identifier, qualified or not.
fn quoted(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut parts = text.split('`');
    // What stands before the first backquote is outside any span.
    parts.next();
    while let Some(inside) = parts.next() {
        let name = qualified(inside);
        if !name.is_empty() {
            found.push(name.to_string());
        }
        // What follows the closing backquote is outside again.
        parts.next();
    }
    found
}

/// The whole of each span in backquotes in a text: a path as it is written,
/// `std/moves.v`, which no identifier covers.
fn spans(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut parts = text.split('`');
    parts.next();
    while let Some(inside) = parts.next() {
        let path = inside.trim();
        if !path.is_empty() {
            found.push(path.to_string());
        }
        parts.next();
    }
    found
}

// ---- the model ----------------------------------------------------------------------

/// The keywords that start a declaration of the model, after any attribute
/// and `Local`, `Global` or `Program`.
const KEYWORDS: &[&str] = &[
    "Lemma",
    "Theorem",
    "Corollary",
    "Fact",
    "Definition",
    "Fixpoint",
    "Instance",
    "Inductive",
    "Record",
    "Structure",
    "Class",
];

/// Every declaration of `model/theories/`, by name: one name may be declared
/// in several files.
fn declarations() -> BTreeMap<String, Vec<Declaration>> {
    let dir = repo_root().join("model/theories");
    let mut found: BTreeMap<String, Vec<Declaration>> = BTreeMap::new();
    for path in files_under(&dir, "v") {
        let text = read(&path);
        let file = relative(&dir, &path);
        let mut at = 0;
        for line in text.split_inclusive('\n') {
            let start = at;
            at += line.len();
            let Some((keyword, rest)) = declaration_start(line) else {
                continue;
            };
            let name = identifier(rest);
            if name.is_empty() {
                continue;
            }
            let body = &text[start..];
            let statement = statement_of(keyword, body);
            let mut named = vec![name.to_string()];
            if matches!(keyword, "Inductive" | "Record" | "Structure" | "Class") {
                named.extend(parts_of(&statement));
            }
            for name in named {
                found.entry(name).or_default().push(Declaration {
                    file: file.clone(),
                    statement: folded(&statement),
                });
            }
        }
    }
    assert!(!found.is_empty(), "no declaration under {}", dir.display());
    found
}

/// The keyword of a line that starts a declaration, and what follows it.
fn declaration_start(line: &str) -> Option<(&'static str, &str)> {
    let mut rest = line.trim_start();
    if rest.starts_with("#[") {
        rest = rest.split_once(']')?.1.trim_start();
    }
    for prefix in ["Local ", "Global ", "Program "] {
        if let Some(after) = rest.strip_prefix(prefix) {
            rest = after.trim_start();
        }
    }
    KEYWORDS.iter().find_map(|keyword| {
        let after = rest.strip_prefix(keyword)?;
        after
            .starts_with(char::is_whitespace)
            .then(|| (*keyword, after.trim_start()))
    })
}

/// The text of a declaration that starts `body`, from its keyword to its
/// proof: up to `Proof` for a lemma, to `:=` for a definition, and to the
/// end of the sentence for an inductive or a record.
fn statement_of(keyword: &str, body: &str) -> String {
    let end = match keyword {
        "Lemma" | "Theorem" | "Corollary" | "Fact" => word(body, "Proof")
            .or_else(|| word(body, "Qed."))
            .or_else(|| word(body, "Defined.")),
        "Definition" | "Fixpoint" | "Instance" => {
            let assign = body.find(":=");
            let proof = word(body, "Proof");
            match (assign, proof) {
                (Some(a), Some(p)) => Some(a.min(p)),
                (a, p) => a.or(p),
            }
        }
        _ => body.find(".\n"),
    };
    body[..end.unwrap_or(body.len()).min(body.len())].to_string()
}

/// Where `word` first stands in `text` as a word of its own.
fn word(text: &str, word: &str) -> Option<usize> {
    text.match_indices(word).map(|(at, _)| at).find(|&at| {
        let before = text[..at].chars().next_back();
        let after = text[at + word.len()..].chars().next();
        !before.is_some_and(is_identifier_char) && !after.is_some_and(is_identifier_char)
    })
}

/// The constructors of an inductive and the fields of a record, read off
/// its text: a name after `|`, after `:=` or after `{` and `;`.
fn parts_of(statement: &str) -> Vec<String> {
    let Some((_, body)) = statement.split_once(":=") else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for piece in body.split(['|', '{', ';']) {
        let name = identifier(piece.trim_start());
        if !name.is_empty() {
            found.push(name.to_string());
        }
    }
    found
}

/// The declaration a row means by `name`: in one of `files` first, then in
/// a file of the model of its own, then in `gpfsl/`.
fn find<'a>(
    declarations: &'a BTreeMap<String, Vec<Declaration>>,
    name: &str,
    files: &[String],
) -> Option<&'a Declaration> {
    let candidates = declarations.get(name)?;
    let listed = |found: &&Declaration| {
        files
            .iter()
            .any(|file| found.file == *file || found.file.ends_with(&format!("/{file}")))
    };
    candidates
        .iter()
        .find(listed)
        .or_else(|| {
            candidates
                .iter()
                .find(|found| !found.file.starts_with("gpfsl/"))
        })
        .or_else(|| candidates.first())
}

// ---- text ---------------------------------------------------------------------------

/// The identifier `text` starts with, empty when it starts with none.
fn identifier(text: &str) -> &str {
    let end = text
        .char_indices()
        .find(|(at, c)| !(is_identifier_char(*c) && (*at > 0 || !c.is_ascii_digit())))
        .map_or(text.len(), |(at, _)| at);
    &text[..end]
}

/// The identifier `text` starts with, with the dots of a qualified name.
fn qualified(text: &str) -> &str {
    let mut end = identifier(text).len();
    while end > 0 && text[end..].starts_with('.') {
        let next = identifier(&text[end + 1..]).len();
        if next == 0 {
            break;
        }
        end += 1 + next;
    }
    &text[..end]
}

fn is_identifier_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

/// The text with every run of white space one space.
fn folded(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// FNV-1a over the bytes of the text: a hash that does not change with the
/// compiler.
fn hash(text: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

// ---- files --------------------------------------------------------------------------

/// Every file with the extension `extension` under `dir`, in order.
fn files_under(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(dir) = todo.pop() {
        let entries = fs::read_dir(&dir)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
        for entry in entries {
            let path = entry
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()))
                .path();
            if path.is_dir() {
                todo.push(path);
            } else if path.extension().is_some_and(|ext| ext == extension) {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

fn read(path: &Path) -> String {
    fs::read_to_string(path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
}

/// `path` from `dir`, with `/` between its parts.
fn relative(dir: &Path, path: &Path) -> String {
    path.strip_prefix(dir)
        .unwrap_or(path)
        .components()
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}
