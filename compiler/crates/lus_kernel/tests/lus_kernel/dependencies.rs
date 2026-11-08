//! The kernel calls nothing above it (`docs/compiler.md` section 2): it
//! and the data crate it reads depend on the crates listed here and on no
//! other. Cargo then keeps the kernel from calling the checker, since a
//! crate cannot name what it does not depend on.

use std::collections::BTreeSet;

/// What `lus_kernel` may depend on, outside its tests.
const KERNEL: &[&str] = &[
    "lus_term",
    "lus_image",
    "num-bigint",
    // Until the checker certifies what the kernel asks it today.
    "lus_decide",
];

/// What `lus_term` may depend on: the data of the core reads nothing
/// above it either.
const TERM: &[&str] = &["lus_image", "num-bigint", "hashbrown"];

#[test]
fn the_kernel_depends_on_the_data_alone() {
    assert_depends_only_on("lus_kernel", KERNEL);
}

#[test]
fn the_data_depends_on_no_crate_above_it() {
    assert_depends_only_on("lus_term", TERM);
}

fn assert_depends_only_on(krate: &str, allowed: &[&str]) {
    let manifest = lus_testkit::repo_root()
        .join("compiler")
        .join("crates")
        .join(krate)
        .join("Cargo.toml");
    let text = lus_testkit::read_text(&manifest);
    let found = dependencies(&text);
    let extra: Vec<&String> = found
        .iter()
        .filter(|name| !allowed.contains(&name.as_str()))
        .collect();
    assert!(
        extra.is_empty(),
        "{krate} depends on {extra:?}, which is not among {allowed:?} (docs/compiler.md section 2)"
    );
}

/// The names of the crates a manifest depends on to build and to link: the
/// keys of `[dependencies]` and `[build-dependencies]`, plain or under a
/// `[target.'...']`, and of their `[dependencies.name]` tables. The tests'
/// own `[dev-dependencies]` are left out.
fn dependencies(manifest: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut inside = false;
    for line in manifest.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        if let Some(header) = line.strip_prefix('[') {
            let header = header.trim_end_matches(']');
            inside = false;
            // What follows the last `dependencies` is empty for a table of
            // them, and `.name` for the table of one.
            let Some((before, after)) = header.rsplit_once("dependencies") else {
                continue;
            };
            if before.ends_with("dev-") {
                continue;
            }
            match after.strip_prefix('.') {
                Some(name) => {
                    found.insert(name.trim_matches('"').to_string());
                }
                None => inside = after.is_empty(),
            }
            continue;
        }
        if inside && let Some((key, _)) = line.split_once('=') {
            let key = key.trim().trim_matches('"');
            let name = key.split('.').next().unwrap_or(key);
            found.insert(name.to_string());
        }
    }
    found
}

#[test]
fn every_table_of_dependencies_is_read() {
    let manifest = "\
[package]
name = \"x\"

[dependencies]
a = { workspace = true }
b.workspace = true

[dependencies.c]
workspace = true

[build-dependencies]
d = \"1\"

[target.'cfg(unix)'.dependencies]
e = \"1\"

[dev-dependencies]
f = \"1\"

[dev-dependencies.g]
version = \"1\"
";
    let names: Vec<String> = dependencies(manifest).into_iter().collect();
    assert_eq!(names, ["a", "b", "c", "d", "e"]);
}
