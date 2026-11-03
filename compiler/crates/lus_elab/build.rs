//! Gives the compiler an identity made of its sources: the hash of every
//! source file of the crates that check a program and of the command that
//! writes what a check found, of this script, of `Cargo.lock`, of the
//! compiler that builds them, of the profile, the features and the flags
//! given to it. Two builds of the same sources share what they keep; a
//! build of other sources keeps apart.

use std::path::{Path, PathBuf};

fn main() {
    let here = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let crates = here.parent().map(Path::to_path_buf).unwrap_or_default();
    let mut files = Vec::new();
    if let Ok(listed) = std::fs::read_dir(&crates) {
        for entry in listed.flatten() {
            let dir = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();
            // The backend makes no part of what a check finds, the test kit
            // none of what it keeps. The command does: a whole check is kept
            // as the bytes it wrote.
            if !name.starts_with("lus_") || matches!(name.as_str(), "lus_backend" | "lus_testkit") {
                continue;
            }
            println!("cargo:rerun-if-changed={}", dir.join("src").display());
            println!(
                "cargo:rerun-if-changed={}",
                dir.join("Cargo.toml").display()
            );
            files.push(dir.join("Cargo.toml"));
            walk(&dir.join("src"), &mut files);
        }
    }
    files.push(here.join("build.rs"));
    let lock = crates.parent().map(|root| root.join("Cargo.lock"));
    if let Some(lock) = lock {
        println!("cargo:rerun-if-changed={}", lock.display());
        files.push(lock);
    }
    files.sort();
    let mut hasher = blake3::Hasher::new_derive_key("luminus compiler identity 1");
    for file in &files {
        let relative = file.strip_prefix(&crates).unwrap_or(file);
        let text = std::fs::read(file).unwrap_or_default();
        hasher.update(relative.to_string_lossy().as_bytes());
        hasher.update(&(text.len() as u64).to_le_bytes());
        hasher.update(&text);
    }
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = std::process::Command::new(rustc)
        .arg("--version")
        .output()
        .map(|out| out.stdout)
        .unwrap_or_default();
    hasher.update(&version);
    let mut names: Vec<String> = [
        "PROFILE",
        "OPT_LEVEL",
        "DEBUG",
        "TARGET",
        "CARGO_CFG_DEBUG_ASSERTIONS",
        "CARGO_CFG_OVERFLOW_CHECKS",
        "CARGO_ENCODED_RUSTFLAGS",
        "RUSTFLAGS",
    ]
    .map(str::to_owned)
    .into();
    // The features this crate is built with, as Cargo sets one variable for
    // each, in an order of their names.
    let mut features: Vec<String> = std::env::vars_os()
        .filter_map(|(name, _)| name.into_string().ok())
        .filter(|name| name.starts_with("CARGO_FEATURE_"))
        .collect();
    features.sort();
    names.extend(features);
    for name in &names {
        let value = std::env::var_os(name).unwrap_or_default();
        hasher.update(&(name.len() as u64).to_le_bytes());
        hasher.update(name.as_bytes());
        hasher.update(&(value.len() as u64).to_le_bytes());
        hasher.update(value.as_encoded_bytes());
    }
    println!("cargo:rerun-if-env-changed=RUSTFLAGS");
    println!(
        "cargo:rustc-env=LUS_COMPILER_IDENTITY={}",
        hasher.finalize().to_hex()
    );
}

fn walk(dir: &Path, files: &mut Vec<PathBuf>) {
    let Ok(listed) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in listed.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, files);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            files.push(path);
        }
    }
}
