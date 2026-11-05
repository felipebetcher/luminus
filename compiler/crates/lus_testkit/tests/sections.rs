//! The rule of the crate-level doc of `lus_elab`: every `fn` and `struct`
//! seen outside its module, in the files of [`SCOPE`], has a `///` whose
//! headings are `# Cost`, `# Invariants`, `# Mirrors`, `# Called by`, in
//! that order. Rustdoc checks the links it can resolve. This test checks the
//! rest: that the sections are there, and that a name rustdoc cannot reach
//! is the path of an item that exists. Rustdoc reaches no item of a crate
//! the item's own crate does not depend on (the core names the kernel), and
//! no item private to another module. A `# Mirrors` that
//! names an item of another crate is answered by a `# Mirrors` of that item
//! naming it back.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// The files the rule holds for, under `compiler/crates`. A directory
/// stands for every `.rs` file below it.
const SCOPE: &[&str] = &[
    "lus_core/src",
    "lus_kernel/src",
    "lus_elab/src/block.rs",
    "lus_elab/src/call.rs",
    "lus_elab/src/ctx.rs",
    "lus_elab/src/equal_types.rs",
    "lus_elab/src/expr.rs",
    "lus_elab/src/holes.rs",
    "lus_elab/src/hypotheses.rs",
    "lus_elab/src/lambda.rs",
    "lus_elab/src/loops.rs",
    "lus_elab/src/meets.rs",
    "lus_elab/src/statics.rs",
    "lus_elab/src/tokens.rs",
    "lus_elab/src/tokens/scope.rs",
    "lus_elab/src/top.rs",
    "lus_elab/src/unify.rs",
    "lus_elab/src/unify/rename.rs",
];

/// Files of the scope the rule skips: the builder of terms for the tests,
/// which is compiled for the tests only.
const LEFT_OUT: &[&str] = &["lus_core/src/testing.rs"];

/// The headings of the rule, in the order a doc gives them.
const SECTIONS: [&str; 4] = ["Cost", "Invariants", "Mirrors", "Called by"];

/// The sections that hold names only: each code span in them is a link or
/// the path of an item of another crate.
const NAME_SECTIONS: [&str; 2] = ["Mirrors", "Called by"];

/// A body this long or shorter may go without `# Cost`: an accessor, a
/// constructor.
const SHORT_BODY: usize = 3;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Fn,
    Struct,
    Other,
}

/// An item of a source file, as the text shows it.
#[derive(Clone, Debug)]
struct Item {
    /// `lus_core`, `lus_kernel` or `lus_elab`.
    krate: String,
    /// The module path inside the crate, empty at the root.
    module: Vec<String>,
    /// The type of the `impl` the item sits in.
    owner: Option<String>,
    name: String,
    kind: Kind,
    /// Seen outside its module: `public` or `public(...)`.
    shared: bool,
    /// The file, relative to `compiler/crates`, and the 1-based line.
    file: String,
    line: usize,
    doc: String,
    /// The lines between the braces of a `fn`.
    body: usize,
}

impl Item {
    /// The path a doc of another crate names this item by.
    fn path(&self) -> String {
        let mut parts = vec![self.krate.clone()];
        parts.extend(self.module.iter().cloned());
        parts.extend(self.owner.iter().cloned());
        parts.push(self.name.clone());
        parts.join("::")
    }
}

#[test]
fn every_routine_says_what_it_costs_and_what_it_mirrors() {
    let crates = lus_testkit::repo_root().join("compiler").join("crates");
    let mut files = Vec::new();
    for entry in SCOPE {
        collect(&crates, &crates.join(entry), &mut files);
    }
    let mut every = Vec::new();
    for file in &files {
        if LEFT_OUT.contains(&file.as_str()) {
            continue;
        }
        let text = lus_testkit::read_text(&crates.join(file));
        every.extend(items(file, &text));
    }
    let mut wrong = Vec::new();
    for item in &every {
        wrong.extend(faults(item, &crates, &every));
    }
    let checked = every
        .iter()
        .filter(|item| item.shared && item.kind != Kind::Other)
        .count();
    assert!(
        wrong.is_empty(),
        "{} of {checked} items break the rule of the sections (see the crate doc of lus_elab):\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// The `.rs` files at `path`, relative to `crates`, in a fixed order.
fn collect(crates: &Path, path: &Path, out: &mut Vec<String>) {
    if path.is_dir() {
        let mut entries: Vec<_> = match fs::read_dir(path) {
            Ok(entries) => entries.filter_map(Result::ok).map(|e| e.path()).collect(),
            Err(error) => panic!("cannot read {}: {error}", path.display()),
        };
        entries.sort();
        for entry in entries {
            collect(crates, &entry, out);
        }
    } else if path.extension().is_some_and(|ext| ext == "rs") {
        let relative = path.strip_prefix(crates).unwrap_or(path);
        out.push(relative.to_string_lossy().replace('\\', "/"));
    } else if !path.exists() {
        panic!("the scope names {}, which is not there", path.display());
    }
}

/// The crate and the module path of a file such as `lus_core/src/check/mod.rs`.
fn module_of(file: &str) -> (String, Vec<String>) {
    let mut parts: Vec<&str> = file.split('/').collect();
    let krate = parts.remove(0).to_string();
    parts.remove(0);
    let last = parts.pop().unwrap_or("lib.rs");
    let stem = last.trim_end_matches(".rs");
    let mut module: Vec<String> = parts.iter().map(|part| part.to_string()).collect();
    if !matches!(stem, "lib" | "mod") {
        module.push(stem.to_string());
    }
    (krate, module)
}

/// The items of a file. It reads the text as rustfmt leaves it: an `impl`
/// or a `mod` closes on a `}` at its own indent. Modules under
/// `#[cfg(test)]` are skipped.
fn items(file: &str, text: &str) -> Vec<Item> {
    let (krate, module) = module_of(file);
    let lines: Vec<&str> = text.lines().collect();
    let mut found = Vec::new();
    let mut doc: Vec<&str> = Vec::new();
    let mut test_only = false;
    let mut owner: Option<(String, String)> = None;
    let mut index = 0;
    while index < lines.len() {
        let line = lines[index];
        let trimmed = line.trim_start();
        let indent = &line[..line.len() - trimmed.len()];
        if let Some((close, _)) = &owner
            && line == close
        {
            owner = None;
        }
        if let Some(rest) = trimmed.strip_prefix("///") {
            doc.push(rest.strip_prefix(' ').unwrap_or(rest));
            index += 1;
            continue;
        }
        if trimmed.starts_with("#[") {
            test_only |= trimmed.contains("cfg(test)");
            index = attribute_end(&lines, index) + 1;
            continue;
        }
        if trimmed.starts_with("mod ") && trimmed.ends_with('{') && test_only {
            index = closing(&lines, index, indent) + 1;
            doc.clear();
            test_only = false;
            continue;
        }
        if let Some(own) = impl_owner(trimmed) {
            // `impl Error for E {}` opens no block.
            if trimmed.ends_with('{') {
                owner = Some((format!("{indent}}}"), own));
            }
        } else if let Some((shared, kind, name)) = item_head(trimmed)
            && !test_only
        {
            let is_fn = kind == Kind::Fn;
            found.push(Item {
                krate: krate.clone(),
                module: module.clone(),
                owner: if is_fn {
                    owner.as_ref().map(|(_, own)| own.clone())
                } else {
                    None
                },
                name,
                kind,
                shared,
                file: file.to_string(),
                line: index + 1,
                doc: doc.join("\n"),
                body: if is_fn {
                    body_lines(&lines, index, indent)
                } else {
                    0
                },
            });
        }
        doc.clear();
        test_only = false;
        index += 1;
    }
    found
}

/// The last line of an attribute that starts at `index`.
fn attribute_end(lines: &[&str], index: usize) -> usize {
    let mut depth = 0i32;
    for (at, line) in lines.iter().enumerate().skip(index) {
        for c in line.chars() {
            match c {
                '[' | '(' => depth += 1,
                ']' | ')' => depth -= 1,
                _ => {}
            }
        }
        if depth <= 0 {
            return at;
        }
    }
    index
}

/// The line of the `}` that closes the block opened at `index`.
fn closing(lines: &[&str], index: usize, indent: &str) -> usize {
    let close = format!("{indent}}}");
    (index + 1..lines.len())
        .find(|&at| lines[at] == close)
        .unwrap_or(lines.len() - 1)
}

/// The lines between the braces of a `fn` whose head is at `index`. A head
/// that ends in `;` has no body; one that closes on its own line has none
/// either.
fn body_lines(lines: &[&str], index: usize, indent: &str) -> usize {
    for (at, line) in lines.iter().enumerate().skip(index) {
        let line = line.trim_end();
        if line.ends_with(';') && !line.contains('{') {
            return 0;
        }
        if line.ends_with('}') && line.contains('{') {
            return 0;
        }
        if line.ends_with('{') {
            return closing(lines, at, indent).saturating_sub(at + 1);
        }
    }
    0
}

/// The type an `impl` line is for: `impl<'a> Eval<'a> {` and
/// `impl Trait for Eval {` both give `Eval`.
fn impl_owner(trimmed: &str) -> Option<String> {
    let rest = trimmed
        .strip_prefix("unsafe ")
        .unwrap_or(trimmed)
        .strip_prefix("impl")?;
    if !(rest.starts_with('<') || rest.starts_with(' ')) {
        return None;
    }
    let mut rest = skip_generics(rest).trim_start();
    if let Some(at) = rest.rfind(" for ") {
        rest = rest[at + " for ".len()..].trim_start();
    }
    let rest = rest.trim_start_matches('&').trim_start_matches("mutable ");
    let head: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == ':')
        .collect();
    let name = head.rsplit("::").next()?.to_string();
    (!name.is_empty()).then_some(name)
}

/// The text after a leading `<...>`, when there is one.
fn skip_generics(text: &str) -> &str {
    if !text.starts_with('<') {
        return text;
    }
    let mut depth = 0i32;
    for (at, c) in text.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => {
                depth -= 1;
                if depth == 0 {
                    return &text[at + 1..];
                }
            }
            _ => {}
        }
    }
    ""
}

/// Whether a line opens an item, and then whether it is seen outside its
/// module, its kind and its name.
fn item_head(trimmed: &str) -> Option<(bool, Kind, String)> {
    let (shared, mut rest) = if let Some(rest) = trimmed.strip_prefix("public(") {
        (true, rest.split_once(") ")?.1)
    } else if let Some(rest) = trimmed.strip_prefix("public ") {
        (true, rest)
    } else {
        (false, trimmed)
    };
    for qualifier in ["constant ", "async ", "unsafe ", "external \"C\" "] {
        rest = rest.strip_prefix(qualifier).unwrap_or(rest);
    }
    let (kind, rest) = if let Some(rest) = rest.strip_prefix("fn ") {
        (Kind::Fn, rest)
    } else if let Some(rest) = rest.strip_prefix("struct ") {
        (Kind::Struct, rest)
    } else if let Some(rest) = ["enum ", "trait ", "type ", "union "]
        .iter()
        .find_map(|word| rest.strip_prefix(word))
    {
        (Kind::Other, rest)
    } else {
        return None;
    };
    let name: String = rest
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    (!name.is_empty()).then_some((shared, kind, name))
}

/// The sections of a doc, by heading, with the order they come in. Lines in
/// a code block are text, not headings.
fn sections(doc: &str) -> (Vec<String>, BTreeMap<String, String>) {
    let mut order = Vec::new();
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    let mut current: Option<String> = None;
    let mut fenced = false;
    for line in doc.lines() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
        }
        if !fenced && let Some(heading) = line.strip_prefix("# ") {
            let heading = heading.trim().to_string();
            order.push(heading.clone());
            texts.entry(heading.clone()).or_default();
            current = Some(heading);
            continue;
        }
        if let Some(heading) = &current {
            let text = texts.entry(heading.clone()).or_default();
            text.push_str(line);
            text.push('\n');
        }
    }
    (order, texts)
}

/// The code spans of a text, each with whether it is the text of a link
/// (``[`name`]``).
fn spans(text: &str) -> Vec<(String, bool)> {
    let mut found = Vec::new();
    let mut rest = text;
    let mut before = ' ';
    while let Some(open) = rest.find('`') {
        let after_open = &rest[open + 1..];
        let Some(close) = after_open.find('`') else {
            break;
        };
        let prev = rest[..open].chars().last().unwrap_or(before);
        let next = after_open[close + 1..].chars().next().unwrap_or(' ');
        found.push((after_open[..close].to_string(), prev == '[' && next == ']'));
        before = '`';
        rest = &after_open[close + 1..];
    }
    found
}

/// What is wrong with an item, one line per fault.
fn faults(item: &Item, crates: &Path, every: &[Item]) -> Vec<String> {
    if !item.shared || item.kind == Kind::Other {
        return Vec::new();
    }
    let at = format!("{}:{}: `{}`", item.file, item.line, item.name);
    if item.doc.trim().is_empty() {
        return vec![format!("{at} has no `///`")];
    }
    let mut wrong = Vec::new();
    let (order, texts) = sections(&item.doc);
    let ours: Vec<&String> = order
        .iter()
        .filter(|heading| SECTIONS.contains(&heading.as_str()))
        .collect();
    let in_order = ours.windows(2).all(|pair| {
        let place = |h: &String| SECTIONS.iter().position(|s| s == h);
        place(pair[0]) < place(pair[1])
    });
    if !in_order {
        wrong.push(format!(
            "{at}: the sections come as {ours:?}, not in the order {SECTIONS:?}, or one comes twice"
        ));
    }
    for heading in &ours {
        if texts
            .get(*heading)
            .is_none_or(|text| text.trim().is_empty())
        {
            wrong.push(format!("{at}: `# {heading}` is empty"));
        }
    }
    if item.kind == Kind::Fn && item.body > SHORT_BODY && !texts.contains_key("Cost") {
        wrong.push(format!(
            "{at}: a body of {} lines and no `# Cost`",
            item.body
        ));
    }
    for (heading, text) in &texts {
        if !SECTIONS.contains(&heading.as_str()) {
            continue;
        }
        let names_only = NAME_SECTIONS.contains(&heading.as_str());
        for (span, linked) in spans(text) {
            let span = span.trim_end_matches("()");
            let own;
            let reached = if linked {
                foreign_path(span, &item.krate)
            } else if let Some(rest) = span.strip_prefix("crate::") {
                own = format!("{}::{rest}", item.krate);
                Some(own.as_str())
            } else {
                foreign_path(span, &item.krate)
            };
            if let Some(path) = reached {
                if !resolves(crates, path, every) {
                    wrong.push(format!(
                        "{at}: `# {heading}` names `{path}`, which is not there"
                    ));
                }
                if heading == "Mirrors" && !path.starts_with(&format!("{}::", item.krate)) {
                    wrong.extend(answered(item, path, crates, every, &at));
                }
            } else if !linked && span != "lang.md" && (names_only || span.contains("::")) {
                wrong.push(format!(
                    "{at}: `# {heading}` names `{span}` without a link: write [`{span}`]"
                ));
            }
        }
    }
    wrong
}

/// The path of a code span when it names an item of another crate of the
/// workspace: `lus_kernel::eval::whnf` in a doc of `lus_core`, or a caller
/// in `lus_cli`.
fn foreign_path<'a>(span: &'a str, own: &str) -> Option<&'a str> {
    let krate = span.split("::").next()?;
    (krate.starts_with("lus_") && krate != own && span.contains("::")).then_some(span)
}

/// Whether a path names an item of the source: a free item, a method of a
/// type, or a variant of an enum.
fn resolves(crates: &Path, path: &str, every: &[Item]) -> bool {
    if every.iter().any(|item| item.path() == path) {
        return true;
    }
    // A file outside the scope, or a variant: read the file of the longest
    // module prefix that is one.
    let parts: Vec<&str> = path.split("::").collect();
    for cut in (1..parts.len()).rev() {
        let (modules, rest) = parts.split_at(cut);
        let Some(text) = module_text(crates, modules) else {
            continue;
        };
        let file = file_of(modules);
        let found = items(&file, &text);
        return match rest {
            [name] => found
                .iter()
                .any(|item| item.owner.is_none() && item.name == *name),
            [owner, name] => {
                found
                    .iter()
                    .any(|item| item.owner.as_deref() == Some(*owner) && item.name == *name)
                    || text.lines().any(|line| {
                        let line = line.trim_start();
                        line.strip_prefix(name)
                            .and_then(|tail| tail.chars().next())
                            .is_some_and(|c| matches!(c, ' ' | '(' | '{' | ','))
                    })
            }
            _ => false,
        };
    }
    false
}

/// An item of a file outside the scope, read from its module's file.
fn outside(crates: &Path, path: &str) -> Option<Item> {
    let parts: Vec<&str> = path.split("::").collect();
    (1..parts.len()).rev().find_map(|cut| {
        let modules = &parts[..cut];
        let text = module_text(crates, modules)?;
        let file = file_of(modules);
        items(&file, &text)
            .into_iter()
            .find(|item| item.path() == path)
    })
}

/// The file a module path names, as [`module_of`] reads it back.
fn file_of(modules: &[&str]) -> String {
    match modules {
        [krate] => format!("{krate}/src/lib.rs"),
        [krate, inner @ ..] => format!("{krate}/src/{}.rs", inner.join("/")),
        [] => String::new(),
    }
}

/// The text of the file of a module path that starts with its crate.
fn module_text(crates: &Path, modules: &[&str]) -> Option<String> {
    let src = crates.join(modules[0]).join("src");
    let inner = modules[1..].join("/");
    let candidates = if inner.is_empty() {
        vec![src.join("lib.rs")]
    } else {
        vec![
            src.join(format!("{inner}.rs")),
            src.join(&inner).join("mod.rs"),
        ]
    };
    candidates
        .into_iter()
        .find_map(|candidate| fs::read_to_string(candidate).ok())
}

/// A `# Mirrors` that names an item of another crate is answered there: the
/// `# Mirrors` of that item names this one back.
fn answered(item: &Item, path: &str, crates: &Path, every: &[Item], at: &str) -> Option<String> {
    let mine = item.path();
    let other = every
        .iter()
        .find(|other| other.path() == path)
        .cloned()
        .or_else(|| outside(crates, path));
    let back = other.is_some_and(|other| {
        let (_, texts) = sections(&other.doc);
        texts.get("Mirrors").is_some_and(|text| {
            spans(text)
                .iter()
                .any(|(span, _)| span.trim_end_matches("()") == mine)
        })
    });
    (!back).then(|| format!("{at}: mirrors `{path}`, whose `# Mirrors` does not name `{mine}`"))
}

#[test]
fn a_routine_with_a_body_and_no_cost_is_refused() {
    let text = "/// Reads.\npublic fn read() {\n    a();\n    b();\n    c();\n    d();\n}\n";
    let found = items("lus_core/src/eval.rs", text);
    let wrong = faults(&found[0], Path::new("."), &found);
    assert_eq!(wrong.len(), 1, "{wrong:?}");
    assert!(wrong[0].contains("no `# Cost`"), "{wrong:?}");
}

#[test]
fn sections_out_of_order_are_refused() {
    let text = "/// Reads.\n///\n/// # Mirrors\n///\n/// [`b`]\n///\n/// # Cost\n///\n/// Once.\npublic fn read() {}\n";
    let found = items("lus_core/src/eval.rs", text);
    let wrong = faults(&found[0], Path::new("."), &found);
    assert!(
        wrong.iter().any(|w| w.contains("not in the order")),
        "{wrong:?}"
    );
}

#[test]
fn a_name_in_called_by_is_a_link() {
    let text = "/// Reads.\n///\n/// # Called by\n///\n/// `run`.\npublic fn read() {}\n";
    let found = items("lus_core/src/eval.rs", text);
    let wrong = faults(&found[0], Path::new("."), &found);
    assert!(
        wrong.iter().any(|w| w.contains("without a link")),
        "{wrong:?}"
    );
}

#[test]
fn a_mirror_in_another_crate_names_this_one_back() {
    let core =
        "/// Decides.\n///\n/// # Mirrors\n///\n/// `lus_kernel::conv::conv`.\npublic fn conv() {}\n";
    let kernel = "/// Checks.\npublic fn conv() {}\n";
    let mut found = items("lus_core/src/conv.rs", core);
    found.extend(items("lus_kernel/src/conv.rs", kernel));
    let wrong = faults(&found[0], Path::new("."), &found);
    assert!(
        wrong
            .iter()
            .any(|w| w.contains("does not name `lus_core::conv::conv`")),
        "{wrong:?}"
    );
}

#[test]
fn a_method_is_named_through_its_type() {
    let text = "impl<'a> Eval<'a> {\n    /// Forces.\n    pub fn force(&self) {}\n}\n";
    let found = items("lus_core/src/eval.rs", text);
    assert_eq!(found[0].path(), "lus_core::eval::Eval::force");
}

#[test]
fn a_test_module_is_skipped() {
    let text =
        "#[cfg(test)]\nmod tests {\n    pub fn helper() {}\n}\n/// Kept.\npublic fn kept() {}\n";
    let found = items("lus_core/src/eval.rs", text);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].name, "kept");
}
