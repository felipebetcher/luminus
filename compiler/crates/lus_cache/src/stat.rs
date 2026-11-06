//! What the store knows of a file of a worktree: its metadata when it was
//! hashed, so that a file whose metadata did not change is not read again.

use std::fs;
use std::path::Path;

use lus_image::hash::Hash;

/// Nanoseconds in a second.
const NS: i64 = 1_000_000_000;

/// How far a file's mtime must lie before the moment its row was written
/// for the row to stand. A file written in the same tick of the clock of
/// its file system as it was hashed may have changed after the hash with
/// the same mtime. Two seconds covers the coarsest file system in use (FAT);
/// a file that falls inside is only hashed again.
const RACY_NS: i64 = 2 * NS;

/// A file of a worktree as the store knows it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StatRow {
    /// The absolute path of the file.
    pub path: String,
    /// The device of the file system.
    pub dev: u64,
    /// The inode.
    pub ino: u64,
    /// The size in bytes.
    pub size: u64,
    /// The time of the last change of the contents, in nanoseconds since
    /// the epoch.
    pub mtime_ns: i64,
    /// The time of the last change of the inode, in nanoseconds since the
    /// epoch; zero where the platform has none.
    pub ctime_ns: i64,
    /// The hash of the contents, as the caller made it.
    pub hash: Hash,
    /// When the row was made, in nanoseconds since the epoch.
    pub written_ns: i64,
}

/// The metadata of the file at `path`, as a [`StatRow`] keeps it, with its
/// hash unset and `written_ns` now. `None` when the file cannot be read or
/// its path is not UTF-8.
///
/// # Cost
///
/// One `stat` call.
pub fn stat_of(path: &Path) -> Option<StatRow> {
    let meta = fs::metadata(path).ok()?;
    let text = path.to_str()?.to_owned();
    #[cfg(unix)]
    let (dev, ino, mtime_ns, ctime_ns) = {
        use std::os::unix::fs::MetadataExt;
        (
            meta.dev(),
            meta.ino(),
            meta.mtime()
                .saturating_mul(NS)
                .saturating_add(meta.mtime_nsec()),
            meta.ctime()
                .saturating_mul(NS)
                .saturating_add(meta.ctime_nsec()),
        )
    };
    #[cfg(not(unix))]
    let (dev, ino, mtime_ns, ctime_ns) = {
        let modified = meta.modified().ok()?;
        let since = modified.duration_since(std::time::UNIX_EPOCH).ok()?;
        (0, 0, i64::try_from(since.as_nanos()).unwrap_or(i64::MAX), 0)
    };
    Some(StatRow {
        path: text,
        dev,
        ino,
        size: meta.len(),
        mtime_ns,
        ctime_ns,
        hash: Hash::default(),
        written_ns: crate::store::now_ns(),
    })
}

/// Whether `row` still stands for the file as `now` reads it: the same
/// device, inode, size, mtime and ctime, and an mtime older than the row
/// by more than the granularity of the clock. The last is git's rule for
/// racy files: a file changed in the tick it was hashed keeps its mtime.
/// A caller that hashes a file again writes a new row, whose later
/// `written_ns` makes it stand the next time.
///
/// A file whose system gives no inode or no ctime never stands: its size
/// and mtime alone do not tell a file replaced by one of the same size and
/// time, which a copy that keeps times makes. It is read again.
///
/// # Cost
///
/// Constant.
pub fn still(row: &StatRow, now: &StatRow) -> bool {
    now.ino != 0
        && now.ctime_ns != 0
        && row.dev == now.dev
        && row.ino == now.ino
        && row.size == now.size
        && row.mtime_ns == now.mtime_ns
        && row.ctime_ns == now.ctime_ns
        && row.written_ns.saturating_sub(row.mtime_ns) > RACY_NS
}
