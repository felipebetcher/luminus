//! A check that starts from an image of the library on disk says what a
//! check from the source says, and an image that is damaged or made from
//! other texts is not read.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use lus_testkit::repo_root;

/// A directory of its own for one test, empty.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("image")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// A copy of the files of `from` in `to`, one level deep and its folders.
fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap_or_else(|error| panic!("cannot make {}: {error}", to.display()));
    let entries = fs::read_dir(from)
        .unwrap_or_else(|error| panic!("cannot list {}: {error}", from.display()));
    for entry in entries.flatten() {
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            copy_dir(&path, &target);
        } else {
            fs::copy(&path, &target)
                .unwrap_or_else(|error| panic!("cannot copy {}: {error}", path.display()));
        }
    }
}

/// What one check prints: its status, its standard output, and its standard
/// error without the lines that say what was done with images, and whether
/// it read an image.
struct Checked {
    status: Option<i32>,
    out: String,
    err: String,
    read: bool,
}

/// Checks `main.lus` of `dir` over the library in `dir/std`, from the
/// images in `images` when it is given.
fn check(dir: &Path, images: Option<&Path>) -> Checked {
    let mut command = Command::new(env!("CARGO_BIN_EXE_lus"));
    command
        .args(["check", "--root", "std=std", "main.lus"])
        .current_dir(dir)
        .env_remove("LUS_IMAGE_DIR")
        .env("LUS_IMAGE_SAY", "1");
    if let Some(images) = images {
        command.env("LUS_IMAGE_DIR", images);
    }
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("cannot run lus: {error}"));
    let err = String::from_utf8_lossy(&output.stderr);
    let said = |line: &&str| line.starts_with("lus: image") || line.starts_with("lus: no image");
    Checked {
        status: output.status.code(),
        out: String::from_utf8_lossy(&output.stdout).into_owned(),
        err: err
            .lines()
            .filter(|line| !said(line))
            .collect::<Vec<_>>()
            .join("\n"),
        read: err.lines().any(|line| line.starts_with("lus: image read")),
    }
}

/// The one image file of `images`.
fn image_file(images: &Path) -> PathBuf {
    let files: Vec<PathBuf> = fs::read_dir(images)
        .unwrap_or_else(|error| panic!("cannot list {}: {error}", images.display()))
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lusimg"))
        .collect();
    assert_eq!(files.len(), 1, "{files:?}");
    files.into_iter().next().unwrap_or_default()
}

/// Asserts that two checks printed the same.
fn same(cold: &Checked, warm: &Checked) {
    assert_eq!(cold.status, warm.status);
    assert_eq!(cold.out, warm.out);
    assert_eq!(cold.err, warm.err);
}

#[test]
fn a_check_from_an_image_says_what_a_check_from_the_source_says() {
    let dir = scratch("same");
    copy_dir(&repo_root().join("std"), &dir.join("std"));
    fs::copy(repo_root().join("examples/hello.lus"), dir.join("main.lus"))
        .unwrap_or_else(|error| panic!("cannot copy hello.lus: {error}"));
    let images = dir.join("images");
    let cold = check(&dir, None);
    assert_eq!(cold.status, Some(0), "{}{}", cold.out, cold.err);
    let first = check(&dir, Some(&images));
    assert!(!first.read);
    same(&cold, &first);
    let warm = check(&dir, Some(&images));
    assert!(warm.read, "no image was read");
    same(&cold, &warm);

    // A byte changed anywhere, or a file cut short, is not read.
    let file = image_file(&images);
    let bytes = fs::read(&file).unwrap_or_default();
    for at in [9, bytes.len() / 2, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[at] ^= 0x10;
        fs::write(&file, &changed).unwrap_or_else(|error| panic!("cannot write: {error}"));
        let damaged = check(&dir, Some(&images));
        assert!(!damaged.read, "a file changed at {at} was read");
        same(&cold, &damaged);
    }
    fs::write(&file, &bytes[..bytes.len() / 3])
        .unwrap_or_else(|error| panic!("cannot write: {error}"));
    let cut = check(&dir, Some(&images));
    assert!(!cut.read, "a file cut short was read");
    same(&cold, &cut);

    // A module of the library with another text is another library: the
    // image of the old one is not read.
    fs::write(&file, &bytes).unwrap_or_else(|error| panic!("cannot write: {error}"));
    let effects = dir.join("std/effects.lus");
    let mut text = fs::read_to_string(&effects).unwrap_or_default();
    text.push_str("\n// changed\n");
    fs::write(&effects, text).unwrap_or_else(|error| panic!("cannot write: {error}"));
    let stale = check(&dir, Some(&images));
    assert!(!stale.read, "the image of another text was read");
    same(&check(&dir, None), &stale);
}
