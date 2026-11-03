//! A check that reads the same files as a check before it writes what that
//! check wrote, without checking again.
//!
//! What a check writes is a function of its arguments, of this compiler and
//! of what it reads of the file system: the text of each file it reads,
//! what each path it asks of is, and the files under each directory it
//! lists. A check is run over a record of those reads; the record, with what
//! the check wrote and its status, is kept under the key of its arguments.
//! A later check with the same key asks the same of the file system again,
//! in the same order, and when every answer is the same writes what was
//! kept. A file whose size, times and inode are those the store saw it with
//! is not read again (`lus_cache::still`).

use std::cell::RefCell;
use std::path::{Path, PathBuf};

use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};

use crate::args::Check;

/// One question the check asked of the file system, with a hash of the
/// answer.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Call {
    Read(String, Hash),
    Identity(String, Hash),
    List(String, Hash),
}

lus_image::image_enum!(Call { 0 = Read(a0, a1), 1 = Identity(a0, a1), 2 = List(a0, a1) });

/// What a check asked and wrote.
#[derive(Clone, Debug)]
struct Kept {
    calls: Vec<Call>,
    out: Vec<u8>,
    err: Vec<u8>,
    status: u8,
}

lus_image::image_struct!(Kept {
    calls,
    out,
    err,
    status
});

/// The version of the bytes of a kept check.
const VERSION: u32 = 1;

/// The files of this machine, with every question asked of them kept, and
/// what the store is to know of each file read.
pub(crate) struct Recorded {
    calls: RefCell<Vec<Call>>,
    stats: RefCell<Vec<lus_cache::StatRow>>,
}

impl Recorded {
    pub(crate) fn new() -> Recorded {
        Recorded {
            calls: RefCell::new(Vec::new()),
            stats: RefCell::new(Vec::new()),
        }
    }
}

/// Reads a file, with what its metadata was just before the read when it is
/// the same just after: a file that changed while it was read has none.
fn read_with_stat(path: &str) -> (Result<String, ReadError>, Option<lus_cache::StatRow>) {
    let full = absolute(path);
    let before = lus_cache::stat_of(&full);
    let found = DiskFiles.read(path);
    let after = lus_cache::stat_of(&full);
    let same = match (&before, &after) {
        (Some(one), Some(two)) => {
            (one.dev, one.ino, one.size, one.mtime_ns, one.ctime_ns)
                == (two.dev, two.ino, two.size, two.mtime_ns, two.ctime_ns)
        }
        _ => false,
    };
    let stat = before.filter(|_| same).map(|mut row| {
        row.hash = read_hash(&found);
        row
    });
    (found, stat)
}

fn read_hash(found: &Result<String, ReadError>) -> Hash {
    let mut hasher = Hasher::new("luminus cache 1 file");
    match found {
        Ok(text) => hasher.u8(0).sized(text.as_bytes()),
        Err(error) => hasher.u8(1).text(&error.reason()),
    };
    hasher.finish_hash()
}

fn identity_hash(found: &Option<String>) -> Hash {
    let mut hasher = Hasher::new("luminus cache 1 identity");
    match found {
        Some(text) => hasher.u8(1).text(text),
        None => hasher.u8(0),
    };
    hasher.finish_hash()
}

fn list_hash(found: &Option<Vec<String>>) -> Hash {
    let mut hasher = Hasher::new("luminus cache 1 listing");
    match found {
        Some(names) => {
            hasher.u8(1).u64(names.len() as u64);
            for name in names {
                hasher.text(name);
            }
        }
        None => {
            hasher.u8(0);
        }
    }
    hasher.finish_hash()
}

impl Files for Recorded {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        let (found, stat) = read_with_stat(path);
        self.calls
            .borrow_mut()
            .push(Call::Read(path.to_string(), read_hash(&found)));
        self.stats.borrow_mut().extend(stat);
        found
    }

    fn identity(&self, path: &str) -> Option<String> {
        let found = DiskFiles.identity(path);
        self.calls
            .borrow_mut()
            .push(Call::Identity(path.to_string(), identity_hash(&found)));
        found
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let found = DiskFiles.list(dir);
        self.calls
            .borrow_mut()
            .push(Call::List(dir.to_string(), list_hash(&found)));
        found
    }
}

/// The key of a check: this compiler, its arguments and the directory it
/// runs in. `None` when the check writes what changes from run to run, the
/// time of its phases, or when there is no store.
pub(crate) fn key(check: &Check) -> Option<Hash> {
    // `LUS_CACHE_RUNS=off` checks again, taking only what each statement
    // kept, so the cache of statements can be measured alone.
    let off = std::env::var("LUS_CACHE_RUNS").is_ok_and(|value| value == "off");
    if check.timings || off || std::env::var_os("LUS_READS").is_some() {
        return None;
    }
    lus_elab::kept::with_store(|_| ())?;
    let dir = std::env::current_dir().ok()?;
    let mut hasher = Hasher::new("luminus cache 1 run");
    hasher
        .hash(&lus_elab::kept::identity())
        .u32(VERSION)
        .text("check")
        .text(&format!("{check:?}"))
        .text(&dir.to_string_lossy());
    Some(hasher.finish_hash())
}

/// The absolute path of a path the check named.
fn absolute(path: &str) -> PathBuf {
    let path = Path::new(path);
    if path.is_absolute() {
        return path.to_path_buf();
    }
    std::env::current_dir()
        .map(|dir| dir.join(path))
        .unwrap_or_else(|_| path.to_path_buf())
}

/// Whether a file reads now as the hash says: by what the store saw of it
/// when its size, times and inode are the same, else by reading it.
fn reads_as(
    store: &lus_cache::Store,
    path: &str,
    hash: &Hash,
    stats: &mut Vec<lus_cache::StatRow>,
) -> bool {
    let full = absolute(path);
    let name = full.to_string_lossy().to_string();
    let now = lus_cache::stat_of(&full);
    if let (Some(now), Some(row)) = (&now, store.stat(&name))
        && lus_cache::still(&row, now)
    {
        return row.hash == *hash;
    }
    let (found, stat) = read_with_stat(path);
    stats.extend(stat);
    read_hash(&found) == *hash
}

/// What a check with this key wrote, when every question it asked of the
/// file system has the same answer now: standard output, standard error
/// and the status.
pub(crate) fn replay(key: &Hash) -> Option<(Vec<u8>, Vec<u8>, u8)> {
    lus_elab::kept::with_store(|store| {
        let mut stats = Vec::new();
        let rows = store.rows(lus_cache::Table::Run, key);
        let mut found = None;
        // The newest first: the check run last is the likeliest to match.
        for row in rows.iter().rev() {
            let mut reader = Reader::new(&row.bytes);
            if u32::get(&mut reader).ok() != Some(VERSION) {
                continue;
            }
            let Ok(kept) = Kept::get(&mut reader) else {
                continue;
            };
            let holds = kept.calls.iter().all(|call| match call {
                Call::Read(path, hash) => reads_as(store, path, hash, &mut stats),
                Call::Identity(path, hash) => identity_hash(&DiskFiles.identity(path)) == *hash,
                Call::List(dir, hash) => list_hash(&DiskFiles.list(dir)) == *hash,
            });
            if holds {
                store.used(&[row.id]);
                found = Some((kept.out, kept.err, kept.status));
                break;
            }
        }
        if !stats.is_empty() {
            let mut write = store.write();
            for row in &stats {
                write.stat(row);
            }
            write.commit();
        }
        found
    })
    .flatten()
}

/// Keeps what a check wrote, with the questions it asked.
pub(crate) fn keep(key: &Hash, files: &Recorded, out: &[u8], err: &[u8], status: u8) {
    let calls = files.calls.borrow().clone();
    let stats = files.stats.borrow().clone();
    let kept = Kept {
        calls,
        out: out.to_vec(),
        err: err.to_vec(),
        status,
    };
    let mut writer = Writer::new();
    VERSION.put(&mut writer);
    kept.put(&mut writer);
    let Ok(bytes) = writer.finish() else {
        return;
    };
    lus_elab::kept::with_store(|store| {
        let mut write = store.write();
        write.row(lus_cache::Table::Run, key, &bytes);
        for row in &stats {
            write.stat(row);
        }
        write.commit();
    });
}

/// Waits while another process checks the same sources, so that this check
/// takes what that one kept in place of making it a second time. The key is
/// the compiler, the arguments and the text of every file the check reads,
/// so two worktrees of one commit meet. The lock is held until it is
/// dropped; `None` when there is no store, or when the other process holds
/// it past `limit`.
pub(crate) fn claim(
    check: &Check,
    sources: &lus_diag::source::SourceMap,
    limit: std::time::Duration,
) -> Option<lus_cache::Claim> {
    let mut hasher = Hasher::new("luminus cache 1 sources");
    hasher.hash(&lus_elab::kept::identity()).text(&format!(
        "{:?} {:?} {:?}",
        check.target, check.format, check.timings
    ));
    for file in sources.ids() {
        hasher
            .text(sources.path(file))
            .sized(sources.text(file).as_bytes());
    }
    let key = hasher.finish_hash();
    lus_elab::kept::with_store(|store| {
        loop {
            match store.claim(&key) {
                lus_cache::Claimed::Mine(claim) => return Some(claim),
                lus_cache::Claimed::Busy(waiter) => {
                    if !waiter.wait(limit) {
                        return None;
                    }
                }
            }
        }
    })
    .flatten()
}

/// Removes from the store what was not used for [`lus_cache::KEEP_DAYS`]
/// and what passes [`lus_cache::MAX_BYTES`], at most once a day.
pub(crate) fn collect() {
    lus_elab::kept::with_store(|store| store.gc(lus_cache::KEEP_DAYS, lus_cache::MAX_BYTES, false));
}
