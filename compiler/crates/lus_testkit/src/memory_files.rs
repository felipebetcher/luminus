//! Files in memory for the tests of the compiler: a path and the text at it.
//!
//! It knows nothing of the compiler. A crate that reads files puts its own
//! trait on this map, so that this crate keeps no dependency of the workspace.

use std::collections::BTreeMap;

/// A set of files in memory, each with its text. The paths are made plain, so
/// that `./a/b.lus`, `a//b.lus` and `a/c/../b.lus` are one file, as they are
/// on a disk.
#[derive(Clone, Default, Debug)]
pub struct MemoryFiles {
    files: BTreeMap<String, String>,
}

impl MemoryFiles {
    /// A set that holds no file.
    pub fn new() -> Self {
        MemoryFiles::default()
    }

    /// A set that holds each path with its text.
    pub fn with(files: &[(&str, &str)]) -> Self {
        let mut made = MemoryFiles::new();
        for (path, text) in files {
            made.insert(path, text);
        }
        made
    }

    /// Adds a file, or replaces the text of the one that is there already.
    pub fn insert(&mut self, path: &str, text: &str) {
        self.files.insert(plain(path), text.to_string());
    }

    /// The text of a file, or `None` when no file sits at that path.
    pub fn get(&self, path: &str) -> Option<&str> {
        self.files.get(&plain(path)).map(String::as_str)
    }

    /// Every path of the set, made plain, in the order of their bytes.
    pub fn paths(&self) -> impl Iterator<Item = &str> {
        self.files.keys().map(String::as_str)
    }

    /// How many files the set holds.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// True when the set holds no file.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }
}

/// The path as the map keeps it, made plain by the text alone: `//` is `/`, a
/// `.` part is dropped, and `dir/..` is dropped. The directory that holds
/// everything is the empty text. A leading `..` stays, because no text can say
/// what it leads to.
///
/// It is the form paths are compared by, not the form a run prints: the
/// compiler has the same rule, so that a file in memory is one file however a
/// test spells it, as `canonicalize` makes it one on a disk.
pub fn plain(path: &str) -> String {
    let rooted = path.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            // `//` and `/./` name the place they are in.
            "" | "." => {}
            ".." => match parts.last() {
                Some(last) if *last != ".." => {
                    parts.pop();
                }
                // The directory that holds everything holds itself.
                None if rooted => {}
                _ => parts.push(".."),
            },
            name => parts.push(name),
        }
    }
    let joined = parts.join("/");
    if rooted { format!("/{joined}") } else { joined }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_keeps_its_text() {
        let mut files = MemoryFiles::new();
        files.insert("a.lus", "x = 1;\n");
        assert_eq!(files.get("a.lus"), Some("x = 1;\n"));
        assert_eq!(files.len(), 1);
        assert!(!files.is_empty());
    }

    #[test]
    fn a_set_with_no_file_holds_nothing() {
        let files = MemoryFiles::new();
        assert!(files.is_empty());
        assert_eq!(files.get("a.lus"), None);
    }

    #[test]
    fn with_holds_every_file_it_was_given() {
        let files = MemoryFiles::with(&[("a.lus", "one"), ("b/c.lus", "two")]);
        assert_eq!(files.get("a.lus"), Some("one"));
        assert_eq!(files.get("b/c.lus"), Some("two"));
    }

    #[test]
    fn two_spellings_of_one_path_are_one_file() {
        let mut files = MemoryFiles::new();
        files.insert("./src/a.lus", "one");
        assert_eq!(files.get("src/a.lus"), Some("one"));
        files.insert("src//a.lus", "two");
        assert_eq!(files.get("./src/a.lus"), Some("two"));
        files.insert("src/deep/../a.lus", "three");
        assert_eq!(files.get("src/a.lus"), Some("three"));
        assert_eq!(files.len(), 1);
    }

    #[test]
    fn the_paths_come_out_in_order() {
        let files = MemoryFiles::with(&[("b.lus", ""), ("a.lus", ""), ("a/b.lus", "")]);
        let paths: Vec<&str> = files.paths().collect();
        assert_eq!(paths, vec!["a.lus", "a/b.lus", "b.lus"]);
    }

    #[test]
    fn plain_drops_what_names_the_same_place() {
        assert_eq!(plain("src/"), "src");
        assert_eq!(plain("src///"), "src");
        assert_eq!(plain("./src"), "src");
        assert_eq!(plain("././src"), "src");
        assert_eq!(plain("src//a.lus"), "src/a.lus");
        assert_eq!(plain("src/./a.lus"), "src/a.lus");
        assert_eq!(plain("."), "");
        assert_eq!(plain("./"), "");
        assert_eq!(plain("/"), "/");
    }

    #[test]
    fn plain_drops_a_directory_that_dot_dot_leaves() {
        assert_eq!(plain("src/../a.lus"), "a.lus");
        assert_eq!(plain("a/b/../../c.lus"), "c.lus");
        assert_eq!(plain("src/.."), "");
        assert_eq!(plain("/a/../b.lus"), "/b.lus");
        // The root holds itself, and a `..` that leads out of the path stays.
        assert_eq!(plain("/../a.lus"), "/a.lus");
        assert_eq!(plain("../src"), "../src");
        assert_eq!(plain("../../src"), "../../src");
        assert_eq!(plain("a/../../src"), "../src");
    }
}
