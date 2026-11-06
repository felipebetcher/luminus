//! Whether a run uses the store, and where the store is.

use std::path::PathBuf;

use lus_image::hash::Hash;

/// Whether a run uses the store.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// The store is not opened: every run checks everything.
    Off,
    /// What the store holds is taken, and what a run checks is kept.
    On,
    /// Everything is checked again and compared with what the store holds.
    /// The store opens as for `On`; the comparison is the caller's.
    Verify,
}

/// How a run opens the store.
#[derive(Clone, Debug)]
pub struct Config {
    /// Whether the store is used.
    pub mode: Mode,
    /// The directory of the local store, which this user's processes write.
    pub dir: PathBuf,
    /// The compiler: a compiler built from other sources has another store.
    pub identity: Hash,
    /// Stores made elsewhere, read only and never written. Each is a
    /// directory laid out as `dir` is, or the file of a store itself.
    pub read_only: Vec<PathBuf>,
    /// Whether to say on standard error why the store is not used or why a
    /// write was dropped, once in a process.
    pub say: bool,
}

impl Config {
    /// The configuration of a compiler of `identity`, from the environment.
    ///
    /// - `LUS_CACHE`: `off`, `on` or `verify`; `default` when unset or
    ///   anything else.
    /// - `LUS_CACHE_DIR`: the directory of the local store. Else the user's
    ///   cache directory: `$XDG_CACHE_HOME/luminus` or `~/.cache/luminus` on
    ///   Linux, `~/Library/Caches/luminus` on macOS, `%LOCALAPPDATA%\luminus`
    ///   on Windows. With no home the directory is empty and the store is
    ///   not opened.
    /// - `LUS_CACHE_FROM`: the read-only stores, separated by the platform's
    ///   path separator, asked in order after the local one.
    /// - `LUS_CACHE_SAY`: set and neither empty nor `0`, the store says why
    ///   it is not used.
    ///
    /// # Cost
    ///
    /// A few reads of the environment.
    pub fn from_env(identity: Hash, default: Mode) -> Config {
        let mode = match std::env::var("LUS_CACHE").as_deref() {
            Ok("off") => Mode::Off,
            Ok("on") => Mode::On,
            Ok("verify") => Mode::Verify,
            _ => default,
        };
        let dir = match std::env::var_os("LUS_CACHE_DIR") {
            Some(dir) if !dir.is_empty() => PathBuf::from(dir),
            _ => user_cache_dir().unwrap_or_default(),
        };
        let read_only = match std::env::var_os("LUS_CACHE_FROM") {
            Some(list) => std::env::split_paths(&list)
                .filter(|path| !path.as_os_str().is_empty())
                .collect(),
            None => Vec::new(),
        };
        let say = std::env::var_os("LUS_CACHE_SAY").is_some_and(|v| !v.is_empty() && v != "0");
        Config {
            mode,
            dir,
            identity,
            read_only,
            say,
        }
    }
}

/// The directory of the user's caches of this compiler, as each platform
/// places them.
fn user_cache_dir() -> Option<PathBuf> {
    if cfg!(target_os = "macos") {
        return home().map(|home| home.join("Library").join("Caches").join("luminus"));
    }
    if cfg!(windows) {
        return std::env::var_os("LOCALAPPDATA")
            .filter(|dir| !dir.is_empty())
            .map(|dir| PathBuf::from(dir).join("luminus"));
    }
    // The XDG rule: a relative value is ignored.
    if let Some(dir) = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|dir| dir.is_absolute())
    {
        return Some(dir.join("luminus"));
    }
    home().map(|home| home.join(".cache").join("luminus"))
}

/// The user's home directory, from `HOME`.
fn home() -> Option<PathBuf> {
    std::env::var_os("HOME")
        .filter(|home| !home.is_empty())
        .map(PathBuf::from)
}
