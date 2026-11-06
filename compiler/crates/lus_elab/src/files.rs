//! Where a run gets its files: one trait, the disk behind it, and, for the
//! tests, a map in memory.
//!
//! Everything the loader reads goes through [`Files`], so a test builds a whole
//! repository in memory and no test of the module graph touches the disk.

use std::fs;
use std::io;
use std::path::Path;

/// The largest source file. A span is a `u32`, so a larger file is refused.
pub const MAX_BYTES: u64 = u32::MAX as u64;

/// Why a file could not be read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ReadError {
    /// No file sits at that path.
    NotFound,
    /// The bytes of the file are not UTF-8.
    NotUtf8,
    /// The file is larger than [`MAX_BYTES`].
    TooLarge,
    /// Anything else the file system said, in its own words.
    Other(String),
}

impl ReadError {
    /// The reason as a run prints it, as in `lus: PATH: REASON`.
    pub fn reason(&self) -> String {
        match self {
            ReadError::NotFound => "not found".to_string(),
            ReadError::NotUtf8 => "not UTF-8".to_string(),
            ReadError::TooLarge => {
                format!("too large: a source file is at most {MAX_BYTES} bytes")
            }
            ReadError::Other(text) => text.clone(),
        }
    }
}

/// The file system as the loader sees it.
pub trait Files {
    /// The text of the file at `path`, or why it could not be read.
    fn read(&self, path: &str) -> Result<String, ReadError>;

    /// The same text for the same file however it is reached, so that two
    /// paths that lead to one file give one module. `None` when there is no
    /// file at that path.
    fn identity(&self, path: &str) -> Option<String>;

    /// Every `*.lus` file under a directory, at any depth, each as the path
    /// below it with `/` between its names. `None` when the path is not a
    /// directory, or cannot be read as one: the caller then reads it as a file
    /// and reports what that says.
    fn list(&self, dir: &str) -> Option<Vec<String>>;
}

/// The text of the module `std.target` of a run for the machine that the
/// constructor `fixed_integers` of its `Target` names. The compiler writes this
/// module and no directory holds it (`lang.md` 6).
pub fn target_module(machine: &str) -> String {
    format!(
        "// target.lus\n\
         // The machine this run checks and builds for. The compiler writes this\n\
         // module for each run, from `--target`, and no directory holds it\n\
         // (lang.md 6). A size, a constant or a record that differs between the\n\
         // machines is a `match` on `target`, checked for the machine of the run.\n\
         \n\
         public Target = free type {{ public Arm64Apple, public X86_64Linux }};\n\
         \n\
         public target: Target = .{machine};\n"
    )
}

/// One file held in memory over another file system: the module a run
/// writes for itself, as `std.target` (`lang.md` 6). Its path reads its
/// text, has an identity of its own, and is listed in no directory; every
/// other path goes to the files below.
pub struct Overlay<'a> {
    /// The file system below.
    pub below: &'a dyn Files,
    /// The path of the file, as the loader asks for it.
    pub path: String,
    /// Its text.
    pub text: String,
}

impl Files for Overlay<'_> {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == self.path {
            true => Ok(self.text.clone()),
            false => self.below.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        // No file of the disk has a name that starts with a NUL.
        match path == self.path {
            true => Some(format!("\0{path}")),
            false => self.below.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        self.below.list(dir)
    }
}

/// The files of this machine, read with `std::fs`.
#[derive(Clone, Copy, Default, Debug)]
pub struct DiskFiles;

impl Files for DiskFiles {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        let path = on_disk(path);
        let size = fs::metadata(path).map_err(of_io)?.len();
        if size > MAX_BYTES {
            return Err(ReadError::TooLarge);
        }
        let bytes = fs::read(path).map_err(of_io)?;
        String::from_utf8(bytes).map_err(|_| ReadError::NotUtf8)
    }

    fn identity(&self, path: &str) -> Option<String> {
        // The canonical path names one file whatever way it was reached, links
        // and `..` included.
        Some(
            fs::canonicalize(on_disk(path))
                .ok()?
                .to_string_lossy()
                .into_owned(),
        )
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = on_disk(dir);
        if !fs::metadata(dir).ok()?.is_dir() {
            return None;
        }
        let mut found = walk(dir)?;
        found.sort();
        Some(found)
    }
}

/// The path the file system is asked for. A path of a run is printed with
/// its leading `./` dropped, so the directory the run is in is the empty
/// text, which the file system knows as `.`.
fn on_disk(path: &str) -> &Path {
    Path::new(if path.is_empty() { "." } else { path })
}

/// Every `*.lus` file under `top`, each as the path below it, in no order. It
/// gives `None` when `top` itself cannot be read; a directory below it that
/// cannot be read is left out.
///
/// The directories that are still to be read are held in a `ArrayList` and not in
/// the call stack, so that a deep tree cannot fill it.
fn walk(top: &Path) -> Option<Vec<String>> {
    let mut found = Vec::new();
    let mut stack = vec![(top.to_path_buf(), String::new())];
    let mut at_top = true;
    while let Some((dir, below)) = stack.pop() {
        let entries = match fs::read_dir(&dir) {
            Ok(entries) => entries,
            // Only the first turn reads the directory the walk starts at.
            Err(_) if at_top => return None,
            Err(_) => continue,
        };
        at_top = false;
        for entry in entries.flatten() {
            // The kind of the entry itself, so a link to a directory is not
            // walked and a loop of links cannot turn the walk into a circle.
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            let name = entry.file_name().to_string_lossy().into_owned();
            let path = if below.is_empty() {
                name
            } else {
                format!("{below}/{name}")
            };
            if kind.is_dir() {
                stack.push((entry.path(), path));
            } else if entry.path().extension().is_some_and(|end| end == "lus") {
                found.push(path);
            }
        }
    }
    Some(found)
}

/// What the file system said, as a [`ReadError`].
fn of_io(error: io::Error) -> ReadError {
    match error.kind() {
        // A root that is a plain file has no file below it, as one that is not
        // there has none: the run asks the next root and says nothing.
        io::ErrorKind::NotFound | io::ErrorKind::NotADirectory => ReadError::NotFound,
        _ => ReadError::Other(error.to_string()),
    }
}

#[cfg(any(test, feature = "testing"))]
pub use memory::MemoryFiles;

#[cfg(any(test, feature = "testing"))]
mod memory {
    use super::{Files, ReadError};
    use lus_testkit::memory_files::{self, MemoryFiles as Map};

    /// Files in memory: the map of `lus_testkit` with the [`Files`] of this
    /// crate on it. The map itself knows nothing of this crate, so that
    /// `lus_testkit` keeps no dependency of the workspace.
    #[derive(Clone, Default, Debug)]
    pub struct MemoryFiles {
        map: Map,
    }

    impl MemoryFiles {
        /// A set that holds no file.
        pub fn new() -> Self {
            MemoryFiles::default()
        }

        /// A set that holds each path with its text.
        pub fn with(files: &[(&str, &str)]) -> Self {
            MemoryFiles {
                map: Map::with(files),
            }
        }

        /// Adds a file, or replaces the text of the one that is there already.
        pub fn insert(&mut self, path: &str, text: &str) {
            self.map.insert(path, text);
        }

        /// The map the files live in.
        pub fn map(&self) -> &Map {
            &self.map
        }
    }

    impl Files for MemoryFiles {
        fn read(&self, path: &str) -> Result<String, ReadError> {
            match self.map.get(path) {
                Some(text) => Ok(text.to_string()),
                None => Err(ReadError::NotFound),
            }
        }

        fn identity(&self, path: &str) -> Option<String> {
            // The plain path names one file, so `./a.lus`, `a.lus` and
            // `b/../a.lus` are one module here as `canonicalize` makes them one
            // on a disk.
            self.map.get(path)?;
            Some(memory_files::plain(path))
        }

        fn list(&self, dir: &str) -> Option<Vec<String>> {
            let dir = memory_files::plain(dir);
            let prefix = if dir.is_empty() {
                String::new()
            } else if dir.ends_with('/') {
                dir.clone()
            } else {
                format!("{dir}/")
            };
            let mut below_it = false;
            let mut found = Vec::new();
            for path in self.map.paths() {
                let Some(below) = path.strip_prefix(prefix.as_str()) else {
                    continue;
                };
                // A map holds files only, so a directory is a path that files
                // sit below. One with no `*.lus` file is still a directory,
                // and the disk answers for it with an empty list.
                below_it = true;
                if below.ends_with(".lus") {
                    found.push(below.to_string());
                }
            }
            if !below_it {
                return None;
            }
            found.sort();
            Some(found)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reason_says_what_went_wrong() {
        assert_eq!(ReadError::NotFound.reason(), "not found");
        assert_eq!(ReadError::NotUtf8.reason(), "not UTF-8");
        assert_eq!(
            ReadError::TooLarge.reason(),
            "too large: a source file is at most 4294967295 bytes"
        );
        assert_eq!(ReadError::Other("broken".to_string()).reason(), "broken");
    }

    #[test]
    fn the_empty_path_is_the_directory_the_run_is_in() {
        // `lus check --root case=. .` prints `.` as the empty path.
        assert_eq!(DiskFiles.list(""), DiskFiles.list("."));
        assert!(DiskFiles.list("").is_some());
        assert_eq!(DiskFiles.identity(""), DiskFiles.identity("."));
    }

    #[test]
    fn a_file_in_memory_gives_its_text() {
        let files = MemoryFiles::with(&[("a.lus", "x = 1;\n")]);
        assert_eq!(files.read("a.lus").ok().as_deref(), Some("x = 1;\n"));
        assert_eq!(files.read("b.lus"), Err(ReadError::NotFound));
        assert_eq!(files.map().len(), 1);
    }

    #[test]
    fn two_spellings_of_one_path_have_one_identity() {
        let files = MemoryFiles::with(&[("src/a.lus", "")]);
        let one = files.identity("src/a.lus");
        assert!(one.is_some());
        assert_eq!(files.identity("./src/a.lus"), one);
        assert_eq!(files.identity("src//a.lus"), one);
        assert_eq!(files.identity("src/deep/../a.lus"), one);
        assert_eq!(files.identity("./src/./a.lus"), one);
        assert_eq!(files.identity("src/b.lus"), None);
        // A file that is read by either spelling is the same file.
        assert_eq!(files.read("src/deep/../a.lus"), files.read("src/a.lus"));
    }

    #[test]
    fn a_directory_in_memory_lists_what_is_under_it() {
        let mut files = MemoryFiles::new();
        files.insert("src/a.lus", "");
        files.insert("src/deep/b.lus", "");
        files.insert("src/notes.txt", "");
        files.insert("other/c.lus", "");
        assert_eq!(
            files.list("src"),
            Some(vec!["a.lus".to_string(), "deep/b.lus".to_string()])
        );
        assert_eq!(files.list("./src/"), files.list("src"));
        assert_eq!(files.list("src/a.lus"), None);
        assert_eq!(files.list("nowhere"), None);
    }

    #[test]
    fn a_directory_in_memory_with_no_lus_file_lists_nothing() {
        // The disk answers for such a directory with an empty list, so the map
        // does too: it is a directory, and it holds no module.
        let files = MemoryFiles::with(&[("notes/one.txt", ""), ("notes/two.md", "")]);
        assert_eq!(files.list("notes"), Some(Vec::new()));
    }

    #[test]
    fn the_disk_lists_a_directory_with_no_lus_file_as_empty() {
        // This directory has only a Markdown file, so it holds no module.
        let dir = std::env::temp_dir().join(format!("lus_elab_no_lus_{}", std::process::id()));
        assert!(fs::create_dir_all(&dir).is_ok());
        assert!(fs::write(dir.join("notes.md"), "").is_ok());
        let found = DiskFiles.list(&dir.to_string_lossy());
        let _ = fs::remove_dir_all(&dir);
        assert_eq!(found, Some(Vec::new()));
    }

    #[test]
    fn a_root_that_is_not_a_directory_has_no_file() {
        // `CLAUDE.md/prelude.lus` is `ENOTDIR`, which is a file that is not
        // there: the run asks the next root instead of stopping at this one.
        let root = lus_testkit::repo_root();
        let path = root.join("CLAUDE.md/prelude.lus");
        assert_eq!(
            DiskFiles.read(&path.to_string_lossy()),
            Err(ReadError::NotFound)
        );
        assert_eq!(DiskFiles.identity(&path.to_string_lossy()), None);
        assert_eq!(DiskFiles.list(&path.to_string_lossy()), None);
    }

    #[test]
    fn the_directory_that_holds_everything_lists_every_file() {
        let files = MemoryFiles::with(&[("a.lus", ""), ("b/c.lus", "")]);
        assert_eq!(
            files.list("."),
            Some(vec!["a.lus".to_string(), "b/c.lus".to_string()])
        );
    }

    #[test]
    fn the_disk_says_when_a_file_is_not_there() {
        let root = lus_testkit::repo_root();
        let path = root.join("std/no_such_file.lus");
        assert_eq!(
            DiskFiles.read(&path.to_string_lossy()),
            Err(ReadError::NotFound)
        );
        assert_eq!(DiskFiles.identity(&path.to_string_lossy()), None);
    }

    #[test]
    fn the_disk_lists_a_directory_and_not_a_file() {
        let root = lus_testkit::repo_root();
        let found = DiskFiles
            .list(&root.join("examples").to_string_lossy())
            .unwrap_or_default();
        assert!(found.contains(&"hello.lus".to_string()), "{found:?}");
        assert!(found.iter().all(|name| name.ends_with(".lus")), "{found:?}");
        assert_eq!(
            DiskFiles.list(&root.join("examples/hello.lus").to_string_lossy()),
            None
        );
        assert_eq!(
            DiskFiles.list(&root.join("nowhere").to_string_lossy()),
            None
        );
    }
}
