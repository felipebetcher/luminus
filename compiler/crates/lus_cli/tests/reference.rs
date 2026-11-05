//! The code blocks of `docs/lang.md`, held against the checker and against
//! the library.
//!
//! A block whose fence says `lus` is a whole file. It is written to a file of
//! its own and run as `lus check --format json --root std=std FILE`. The
//! errors it reports, by line and code, have to be exactly the ones its
//! comments mark: a line with `// error: ... (LUSnnnn)` gives that code
//! there, and no other line gives one. A mark with no code is a failure too.
//!
//! Any other block is a piece of a file. Each definition in it that starts
//! with `public` is shown from `std/` or from `examples/`, so it has to be the
//! text of a top-level definition of that name there, white space and a
//! trailing `,` aside. `..` and `...` in the reference stand for text it
//! leaves out, a body or a field. A `public` definition that neither folder has
//! is a failure: the reference names something the library does not have.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use lus_testkit::repo_root;

mod support;

/// One fenced code block of the reference.
struct Block {
    /// What follows the three backquotes of the opening fence.
    info: String,
    /// The line of `lang.md` the first line of the block stands on, from 1.
    first_line: usize,
    /// The lines between the fences.
    text: String,
}

/// One error as this suite compares it: the line inside the block, from 1,
/// and the code.
type Found = (usize, String);

fn the_reference_has_whole_examples_and_pieces() {
    let blocks = blocks();
    assert!(
        blocks.iter().any(|block| block.info == "lus"),
        "no block of lang.md is marked `lus`"
    );
    assert!(
        blocks.iter().any(|block| block.info.is_empty()),
        "every block of lang.md is marked `lus`"
    );
    for block in &blocks {
        assert!(
            block.info.is_empty() || block.info == "lus",
            "lang.md:{}: a block is marked `{}`, and a block is marked `lus` or not at all",
            block.first_line,
            block.info
        );
    }
}

/// One whole example reports exactly the errors its comments mark, and
/// exits with an error status exactly when it marks one.
fn reports_the_errors_its_comments_mark(block: Block) {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("reference");
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    let at = block.first_line;
    let expected = match marked(&block) {
        Ok(expected) => expected,
        Err(message) => panic!("\n{message}"),
    };
    let path = dir.join(format!("line_{at}.lus"));
    fs::write(&path, &block.text)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
    let (status, out, err) = check(&path);
    let found = match errors_of_json(&out, &path) {
        Ok(found) => found,
        Err(message) => panic!("\nlang.md:{at}: {message}\n{err}"),
    };
    let mut differs = compare(&block, &expected, &found);
    if (status == 0) != expected.is_empty() {
        let _ = writeln!(
            differs,
            "  the run exits with {status}, and the block marks {} errors",
            expected.len()
        );
    }
    assert!(
        differs.is_empty(),
        "\nthe example at lang.md:{at}:\n{differs}{out}{err}"
    );
}

fn every_definition_shown_from_the_library_is_its_text() {
    let library = library();
    let mut failures = Vec::new();
    for block in blocks().iter().filter(|block| block.info != "lus") {
        for (offset, statement) in statements(&block.text) {
            if !statement.starts_with("public ") {
                continue;
            }
            let Some(name) = name_of(&statement) else {
                continue;
            };
            let line = block.first_line + offset;
            let candidates: Vec<&(String, String, String)> = library
                .iter()
                .filter(|(named, _, _)| *named == name)
                .collect();
            if candidates.is_empty() {
                failures.push(format!(
                    "lang.md:{line}: `{name}` is shown as a definition, and either_no_gives_both_no std/ nor examples/ defines it"
                ));
                continue;
            }
            let shown = normal(&statement);
            if candidates
                .iter()
                .any(|(_, _, text)| matches(&shown, &normal(text)))
            {
                continue;
            }
            let mut message =
                format!("lang.md:{line}: `{name}` is not written as the library writes it\n");
            let _ = writeln!(message, "  lang.md: {}", flat(&statement));
            for (_, file, text) in candidates {
                let _ = writeln!(message, "  {file}: {}", flat(text));
            }
            failures.push(message);
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// The fenced code blocks of `docs/lang.md`, in order.
fn blocks() -> Vec<Block> {
    let path = repo_root().join("docs/lang.md");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    let mut found = Vec::new();
    let mut lines = text.lines().enumerate();
    while let Some((index, line)) = lines.next() {
        let Some(info) = line.strip_prefix("```") else {
            continue;
        };
        let mut body = String::new();
        let mut closed = false;
        for (_, inner) in lines.by_ref() {
            if inner.starts_with("```") {
                closed = true;
                break;
            }
            body.push_str(inner);
            body.push('\n');
        }
        assert!(closed, "lang.md:{}: a block is not closed", index + 1);
        found.push(Block {
            info: info.trim().to_string(),
            first_line: index + 2,
            text: body,
        });
    }
    assert!(!found.is_empty(), "lang.md has no code block");
    found
}

/// The errors the comments of a whole example mark, by line and code. A mark
/// that names no code is the error.
fn marked(block: &Block) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for (index, line) in block.text.lines().enumerate() {
        let Some(at) = line.find("// error:") else {
            continue;
        };
        let comment = &line[at..];
        let code = comment
            .rfind("(LUS")
            .map(|start| &comment[start + 1..])
            .and_then(|rest| rest.split_once(')'))
            .map(|(code, _)| code)
            .filter(|code| code.len() == 7 && code[3..].bytes().all(|b| b.is_ascii_digit()));
        let Some(code) = code else {
            return Err(format!(
                "lang.md:{}: an error is marked with no code: write it as `(LUSnnnn)` at the end of the comment",
                block.first_line + index
            ));
        };
        found.push((index + 1, code.to_string()));
    }
    found.sort();
    Ok(found)
}

/// Runs `lus check --format json` on one file with the real `std/` as the
/// root `std`, and gives the exit status, standard output and standard error.
fn check(file: &Path) -> (u8, String, String) {
    let args = vec![
        "check".to_string(),
        "--format".to_string(),
        "json".to_string(),
        "--root".to_string(),
        format!("std={}", repo_root().join("std").to_string_lossy()),
        file.to_string_lossy().into_owned(),
    ];
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, lus_cli::Settings::default(), &mut out, &mut err);
    (
        status,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

/// The line and the code of each error of a run in JSON form, sorted. An
/// error in another file than the example is one this suite does not expect,
/// and comes back as a message.
fn errors_of_json(out: &str, file: &Path) -> Result<Vec<Found>, String> {
    let own = file.to_string_lossy();
    let mut found = Vec::new();
    for line in out.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let value: serde_json::Value = serde_json::from_str(line).map_err(|error| {
            format!("this line of standard output is no JSON object: {error}\n{line}")
        })?;
        // What was not checked is an object of its own, after the errors, and
        // carries no code.
        if value.get("not_checked").is_some() {
            continue;
        }
        let code = value.get("code").and_then(serde_json::Value::as_str);
        let place = value.get("file").and_then(serde_json::Value::as_str);
        let number = value
            .get("start")
            .and_then(|start| start.get("line"))
            .and_then(serde_json::Value::as_u64);
        let (Some(code), Some(place), Some(number)) = (code, place, number) else {
            return Err(format!("a JSON object without a code and a place: {line}"));
        };
        if place != own {
            return Err(format!("{place}:{number}: {code} comes from another file"));
        }
        found.push((
            usize::try_from(number).unwrap_or(usize::MAX),
            code.to_string(),
        ));
    }
    found.sort();
    Ok(found)
}

/// What differs between the marked errors and the reported ones, at the
/// lines of `lang.md`, or nothing.
fn compare(block: &Block, expected: &[Found], found: &[Found]) -> String {
    let expected: BTreeSet<&Found> = expected.iter().collect();
    let found: BTreeSet<&Found> = found.iter().collect();
    let mut message = String::new();
    for (line, code) in expected.difference(&found) {
        let at = block.first_line + line - 1;
        let _ = writeln!(message, "  lang.md:{at}: {code} is marked and did not come");
    }
    for (line, code) in found.difference(&expected) {
        let at = block.first_line + line - 1;
        let _ = writeln!(
            message,
            "  lang.md:{at}: {code} came and no comment marks it"
        );
    }
    message
}

/// Every top-level definition of `std/` and of `examples/`: its name, the
/// file it is in and its text.
fn library() -> Vec<(String, String, String)> {
    let root = repo_root();
    let mut found = Vec::new();
    for dir in ["std", "examples"] {
        let mut paths: Vec<PathBuf> = fs::read_dir(root.join(dir))
            .unwrap_or_else(|error| panic!("cannot read {dir}/: {error}"))
            .filter_map(|entry| entry.ok().map(|entry| entry.path()))
            .filter(|path| path.extension().is_some_and(|extension| extension == "lus"))
            .collect();
        paths.sort();
        for path in paths {
            let text = fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
            let file = format!(
                "{dir}/{}",
                path.file_name()
                    .map(|name| name.to_string_lossy().into_owned())
                    .unwrap_or_default()
            );
            for (_, statement) in statements(&text) {
                if let Some(name) = name_of(&statement) {
                    found.push((name, file.clone(), statement));
                }
            }
        }
    }
    assert!(!found.is_empty(), "std/ and examples/ define nothing");
    found
}

/// The top-level statements of a text, comments left out, each with the
/// line it starts on, from 0. A statement ends at a `;` outside every
/// bracket and every string.
fn statements(text: &str) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    let mut current = String::new();
    let mut start = 0;
    let mut depth = 0_i32;
    for (index, line) in text.lines().enumerate() {
        let mut in_string = false;
        let mut escaped = false;
        let mut chars = line.chars().peekable();
        while let Some(c) = chars.next() {
            if in_string {
                current.push(c);
                if escaped {
                    escaped = false;
                } else if c == '\\' {
                    escaped = true;
                } else if c == '"' {
                    in_string = false;
                }
                continue;
            }
            if c == '/' && chars.peek() == Some(&'/') {
                break;
            }
            if current.trim().is_empty() && !c.is_whitespace() {
                start = index;
            }
            current.push(c);
            match c {
                '"' => in_string = true,
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                ';' if depth == 0 => {
                    found.push((start, current.trim().to_string()));
                    current.clear();
                }
                _ => {}
            }
        }
        current.push('\n');
    }
    if !current.trim().is_empty() {
        found.push((start, current.trim().to_string()));
    }
    found
}

/// The name a statement defines, or declares: `name` of `public external name:
/// T;` and of `name = e;`. A pattern on a module defines no one name.
fn name_of(statement: &str) -> Option<String> {
    let rest = statement
        .strip_prefix("public ")
        .unwrap_or(statement)
        .trim_start();
    let rest = rest.strip_prefix("external ").unwrap_or(rest).trim_start();
    let name: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    let first = name.chars().next()?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return None;
    }
    let after = rest[name.len()..].trim_start();
    (after.starts_with(':') || after.starts_with('=')).then_some(name)
}

/// The text with no white space, no `,` before a closing bracket, and each
/// `...` or `..` written `free`, the one character no statement holds.
fn normal(text: &str) -> String {
    let packed: Vec<char> = text.chars().filter(|c| !c.is_whitespace()).collect();
    let mut out = String::new();
    let mut index = 0;
    while index < packed.len() {
        let c = packed[index];
        let next = packed.get(index + 1).copied();
        if c == ',' && matches!(next, Some(')' | ']' | '}')) {
            index += 1;
            continue;
        }
        if c == '.' && next == Some('.') {
            out.push('*');
            index += 2;
            while packed.get(index) == Some(&'.') {
                index += 1;
            }
            continue;
        }
        out.push(c);
        index += 1;
    }
    out
}

/// True when the library text is the text the reference shows, where each
/// `free` of the reference stands for any text.
fn matches(shown: &str, text: &str) -> bool {
    let pieces: Vec<&str> = shown.split('*').collect();
    let [first, middle @ .., last] = pieces.as_slice() else {
        return shown == text;
    };
    let Some(mut rest) = text.strip_prefix(first) else {
        return false;
    };
    for piece in middle {
        let Some(at) = rest.find(piece) else {
            return false;
        };
        rest = &rest[at + piece.len()..];
    }
    rest.ends_with(last)
}

/// A statement on one line, for a message.
fn flat(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// One test for each whole example, named
/// `every_whole_example_reports_the_errors_its_comments_mark::line_<line>`,
/// beside the tests of their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "the_reference_has_whole_examples_and_pieces",
            the_reference_has_whole_examples_and_pieces,
        ),
        support::plain(
            "every_definition_shown_from_the_library_is_its_text",
            every_definition_shown_from_the_library_is_its_text,
        ),
    ];
    let examples = blocks()
        .into_iter()
        .filter(|block| block.info == "lus")
        .map(|block| (format!("line_{}", block.first_line), block))
        .collect();
    trials.extend(support::each(
        "every_whole_example_reports_the_errors_its_comments_mark",
        examples,
        reports_the_errors_its_comments_mark,
    ));
    support::run(trials)
}
