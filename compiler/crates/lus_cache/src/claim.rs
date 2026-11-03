//! The locks of work in progress, one of 1024 files chosen by the key.
//!
//! A lock is an exclusive `flock` (`File::try_lock`), which the system
//! releases when its process dies, so nothing has to clean up after a
//! crash. The files are never deleted, so there is no race between the
//! removal of a file and a lock on it. Two keys that share a file cost a
//! wait, never a wrong result. A lock is held by an open file, so two
//! threads of one process exclude each other as two processes do.
//!
//! A caller holds at most one claim and waits only while it holds none;
//! then no cycle of waits can form.

use std::fs::{File, OpenOptions, TryLockError};
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};

use lus_image::hash::Hash;

/// The number of lock files.
const LOCKS: u16 = 1024;

/// The first pause of a wait.
const FIRST_PAUSE: Duration = Duration::from_millis(5);

/// The longest pause of a wait.
const LAST_PAUSE: Duration = Duration::from_millis(100);

/// How long a caller waits for the holder of a claim. Past it the caller
/// does the work itself: a holder may be slow, or hold another key of the
/// same lock file, and no run should wait long on another.
pub const CLAIM_WAIT: Duration = Duration::from_secs(3);

/// What [`crate::Store::claim`] found.
pub enum Claimed {
    /// The lock is this caller's until the claim is dropped.
    Mine(Claim),
    /// Another holds the lock.
    Busy(Waiter),
}

/// A held lock, let go when dropped. A claim whose lock file could not be
/// had holds nothing: the work is then done, perhaps twice, and never
/// waited for.
pub struct Claim {
    /// The open lock file, which holds the lock.
    _file: Option<File>,
}

/// A lock another holds, to wait for.
pub struct Waiter {
    /// The lock file, opened by this caller.
    file: File,
}

impl Waiter {
    /// Waits until the holder lets go, or `limit` passes. True when it let
    /// go. Polls `try_lock` with a pause that doubles from 5 ms to 100 ms;
    /// the lock, once had, is let go at once.
    ///
    /// # Cost
    ///
    /// Up to `limit` of sleep, and one system call a pause.
    pub fn wait(self, limit: Duration) -> bool {
        let start = Instant::now();
        let mut pause = FIRST_PAUSE;
        loop {
            match self.file.try_lock() {
                Ok(()) => return true,
                Err(TryLockError::WouldBlock) => {}
                Err(_) => return false,
            }
            let spent = start.elapsed();
            if spent >= limit {
                return false;
            }
            thread::sleep(pause.min(limit - spent));
            pause = (pause * 2).min(LAST_PAUSE);
        }
    }
}

/// The lock of work in progress on `key`, in the store at `dir`.
pub(crate) fn claim(dir: &Path, key: &Hash) -> Claimed {
    let n = u16::from_le_bytes([key.0[0], key.0[1]]) % LOCKS;
    let Some(file) = lock_file(dir, &n.to_string()) else {
        return Claimed::Mine(Claim { _file: None });
    };
    match file.try_lock() {
        Ok(()) => Claimed::Mine(Claim { _file: Some(file) }),
        Err(TryLockError::WouldBlock) => Claimed::Busy(Waiter { file }),
        Err(_) => Claimed::Mine(Claim { _file: None }),
    }
}

/// The lock of the GC of the store at `dir`, when it is free now. The lock
/// is held while the file lives.
pub(crate) fn gc_lock(dir: &Path) -> Option<File> {
    let file = lock_file(dir, "gc")?;
    file.try_lock().ok()?;
    Some(file)
}

/// Opens, making it if need be, the lock file `name` of the store at `dir`.
fn lock_file(dir: &Path, name: &str) -> Option<File> {
    let locks = dir.join("locks");
    crate::store::make_dir(&locks).ok()?;
    OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(locks.join(name))
        .ok()
}
