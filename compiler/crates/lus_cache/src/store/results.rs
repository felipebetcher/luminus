//! The results of the store: an action cache from a key to the hash of a
//! blob, and the blobs, content-addressed and compressed
//! (`docs/compiler.md` 3.10).
//!
//! A result names its blob by the BLAKE3 hash of the blob's bytes, so two
//! keys that made the same bytes share one blob. A reader checks the key
//! of the row it is given and the hash of the bytes it decompresses, and
//! takes a row that fails either as a miss: a torn write, a flipped bit or
//! a row of a damaged store is never read as a result.
//!
//! Writes go to a thread of their own, with its own connection, which
//! hashes and compresses each result and commits them in batches. Checking
//! never waits on SQLite: a write is a send on a channel.

use std::path::PathBuf;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use lus_image::hash::{Hash, hash_bytes};
use rusqlite::{Connection, Transaction, TransactionBehavior, params};

use super::{
    AT_ONCE, DAY, SAID_DROPPED, Store, WAL_LIMIT, connect, file_id, is_broken, now_secs, set_aside,
    with_suffix,
};

/// How long a result waits on the writer thread for others to join its
/// batch.
const BATCH_WAIT: Duration = Duration::from_millis(50);

/// The bytes of compressed results past which a batch is committed at once.
const BATCH_BYTES: usize = 8 << 20;

/// The level of zstd: the fastest of the levels that still compress, since
/// the writer's time is CPU a check pays for.
const LEVEL: i32 = 1;

/// The most bytes a blob decompresses to. A blob of a read-only store is
/// read as untrusted, and one that claims more is a miss.
const MAX_BLOB: u64 = 1 << 30;

/// The context of the hash of a blob.
const BLOB: &str = "luminus cache blob";

/// What the writer thread is asked.
enum Job {
    /// Keep `bytes` as the result of the key.
    Keep(Hash, Vec<u8>),
    /// Mark the results of these keys used today.
    Used(Vec<Hash>),
    /// Commit what waits, then answer.
    Flush(Sender<()>),
}

/// The writer thread of a connection, and the channel to it.
pub(super) struct Writer {
    jobs: Option<Sender<Job>>,
    thread: Option<JoinHandle<()>>,
}

impl Writer {
    /// Starts the thread that writes into `file` for the compiler
    /// `identity`. `opened` is the device and inode the store opened, so
    /// that a broken file is set aside only while it is that file.
    fn start(file: PathBuf, identity: Hash, opened: Option<(u64, u64)>, say: bool) -> Writer {
        let (jobs, received) = mpsc::channel();
        let thread = std::thread::Builder::new()
            .name("lus-cache-writer".to_owned())
            .spawn(move || write_loop(&file, &identity, opened, say, &received))
            .ok();
        Writer {
            jobs: thread.as_ref().map(|_| jobs),
            thread,
        }
    }

    fn send(&self, job: Job) -> bool {
        self.jobs
            .as_ref()
            .is_some_and(|jobs| jobs.send(job).is_ok())
    }
}

impl Drop for Writer {
    /// Closes the channel and waits for the thread, which commits what
    /// waits before it ends: a process does not end before its results are
    /// written.
    fn drop(&mut self) {
        self.jobs = None;
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// A result ready to commit: its key, the hash of its bytes, and those
/// bytes compressed.
struct Ready {
    key: Hash,
    hash: Hash,
    packed: Vec<u8>,
}

/// The loop of the writer thread: gathers results and marks into batches,
/// each committed when [`BATCH_WAIT`] passed since its first, when it holds
/// [`BATCH_BYTES`], when a flush asks, and when the channel closes.
fn write_loop(
    file: &std::path::Path,
    identity: &Hash,
    opened: Option<(u64, u64)>,
    say: bool,
    received: &Receiver<Job>,
) {
    let mut conn = connect(file, identity).ok();
    let mut packing = Duration::ZERO;
    let mut committing = Duration::ZERO;
    let mut written = 0usize;
    let mut ready: Vec<Ready> = Vec::new();
    let mut used: Vec<Hash> = Vec::new();
    let mut bytes = 0usize;
    let mut since: Option<Instant> = None;
    loop {
        let wait = since.map_or(Duration::from_secs(3600), |since| {
            BATCH_WAIT.saturating_sub(since.elapsed())
        });
        let (commit, flushed, done) = match received.recv_timeout(wait) {
            Ok(Job::Keep(key, value)) => {
                let clock = Instant::now();
                let hash = hash_bytes(BLOB, &value);
                written += value.len();
                let packed = zstd::bulk::compress(&value, LEVEL);
                packing += clock.elapsed();
                if let Ok(packed) = packed {
                    bytes += packed.len();
                    ready.push(Ready { key, hash, packed });
                    since.get_or_insert_with(Instant::now);
                }
                (bytes >= BATCH_BYTES, None, false)
            }
            Ok(Job::Used(keys)) => {
                used.extend(keys);
                since.get_or_insert_with(Instant::now);
                (false, None, false)
            }
            Ok(Job::Flush(answer)) => (true, Some(answer), false),
            Err(RecvTimeoutError::Timeout) => (true, None, false),
            Err(RecvTimeoutError::Disconnected) => (true, None, true),
        };
        if commit && (!ready.is_empty() || !used.is_empty()) {
            let clock = Instant::now();
            if let Some(open) = &conn
                && let Err(error) = commit_results(open, file, &ready, &used)
            {
                if is_broken(&error) {
                    if opened.is_some() && file_id(file) == opened {
                        set_aside(file);
                    }
                    conn = None;
                }
                if say && !SAID_DROPPED.swap(true, std::sync::atomic::Ordering::Relaxed) {
                    eprintln!("lus: the cache of checking dropped a write: {error}");
                }
            }
            committing += clock.elapsed();
            ready.clear();
            used.clear();
            bytes = 0;
            since = None;
        }
        if let Some(answer) = flushed {
            let _ = answer.send(());
        }
        if done {
            if say && written > 0 {
                eprintln!(
                    "lus: cache: writer: {written} bytes hashed and packed in {packing:?}, committed in {committing:?}"
                );
            }
            return;
        }
    }
}

/// Commits `ready` and the marks of `used` in one `BEGIN IMMEDIATE`
/// transaction, then checkpoints a WAL grown past its limit.
fn commit_results(
    conn: &Connection,
    file: &std::path::Path,
    ready: &[Ready],
    used: &[Hash],
) -> rusqlite::Result<()> {
    let now = now_secs();
    let transaction = Transaction::new_unchecked(conn, TransactionBehavior::Immediate)?;
    {
        let mut blob = transaction
            .prepare_cached("INSERT OR IGNORE INTO main.blob(hash, bytes) VALUES (?1, ?2)")?;
        // A result written again takes the place of the one before, and is
        // used now.
        let mut result = transaction.prepare_cached(
            "INSERT OR REPLACE INTO main.result(key, blob, used) VALUES (?1, ?2, ?3)",
        )?;
        for each in ready {
            blob.execute(params![each.hash.0, each.packed])?;
            result.execute(params![each.key.0, each.hash.0, now])?;
        }
        let mut mark = transaction
            .prepare_cached("UPDATE main.result SET used = ?1 WHERE key = ?2 AND used < ?3")?;
        for key in used {
            mark.execute(params![now, key.0, now - DAY])?;
        }
    }
    transaction.commit()?;
    let wal = with_suffix(file, "-wal");
    if std::fs::metadata(&wal).is_ok_and(|meta| meta.len() > WAL_LIMIT) {
        let _ = conn.execute_batch("PRAGMA main.wal_checkpoint(PASSIVE);");
    }
    Ok(())
}

/// The bytes a blob holds, when they decompress to at most [`MAX_BLOB`]
/// bytes that hash to `hash`.
fn opened(hash: &[u8], packed: &[u8]) -> Option<Vec<u8>> {
    let hash = Hash(<[u8; 32]>::try_from(hash).ok()?);
    let size = zstd::zstd_safe::get_frame_content_size(packed).ok()??;
    if size > MAX_BLOB {
        return None;
    }
    let bytes = zstd::bulk::decompress(packed, usize::try_from(size).ok()?).ok()?;
    (bytes.len() as u64 == size && hash_bytes(BLOB, &bytes) == hash).then_some(bytes)
}

impl Store {
    /// The result kept under `key`: the local store first, then each
    /// read-only store in order. A row that fails its checks is a miss.
    ///
    /// # Cost
    ///
    /// As [`Store::results`] for one key.
    pub fn result(&self, key: &Hash) -> Option<Vec<u8>> {
        self.results(std::slice::from_ref(key)).pop().flatten()
    }

    /// The result kept under each of `keys`, in their order, each from the
    /// first store that holds one that passes its checks. A result of the
    /// local store not used today is marked used, written with the next
    /// batch.
    ///
    /// # Cost
    ///
    /// One query for each store asked and each run of up to [`AT_ONCE`]
    /// keys, a decompression and a BLAKE3 of each blob read. A read-only
    /// store is asked only for the keys the stores before it lack.
    pub fn results(&self, keys: &[Hash]) -> Vec<Option<Vec<u8>>> {
        let mut out: Vec<Option<Vec<u8>>> = keys.iter().map(|_| None).collect();
        let now = now_secs();
        let mut marks = Vec::new();
        for (schema, local) in self.schemas() {
            let missing: Vec<usize> = (0..keys.len()).filter(|&at| out[at].is_none()).collect();
            if missing.is_empty() {
                break;
            }
            for run in missing.chunks(AT_ONCE) {
                match self.results_in(schema, keys, run) {
                    Ok(found) => {
                        for (at, used, bytes) in found {
                            if local && now.saturating_sub(used) >= DAY {
                                marks.push(keys[at]);
                            }
                            out[at] = Some(bytes);
                        }
                    }
                    Err(error) if local => {
                        self.failed(&error);
                        break;
                    }
                    Err(_) => break,
                }
            }
        }
        if !marks.is_empty() {
            self.result_marks.borrow_mut().extend(marks);
        }
        out
    }

    /// The results of the keys at the places `run` of `keys` in one store:
    /// each with its place, the day it was last used, and its bytes.
    fn results_in(
        &self,
        schema: &str,
        keys: &[Hash],
        run: &[usize],
    ) -> rusqlite::Result<Vec<(usize, i64, Vec<u8>)>> {
        // One statement for each size of a run: a short run asks its last
        // key again.
        let size = run.len().next_power_of_two();
        let marks = vec!["?"; size].join(", ");
        let sql = format!(
            "SELECT r.key, r.used, b.hash, b.bytes FROM {schema}.result AS r
             JOIN {schema}.blob AS b ON b.hash = r.blob WHERE r.key IN ({marks})"
        );
        let mut statement = self.conn.prepare_cached(&sql)?;
        let asked: Vec<&[u8; 32]> = (0..size)
            .map(|at| {
                let place = run.get(at).or(run.last()).copied().unwrap_or(0);
                &keys[place].0
            })
            .collect();
        let params: Vec<&dyn rusqlite::ToSql> = asked
            .iter()
            .map(|key| *key as &dyn rusqlite::ToSql)
            .collect();
        let mut rows = statement.query(params.as_slice())?;
        let mut found = Vec::new();
        while let Some(row) = rows.next()? {
            let key = row.get_ref(0)?.as_blob().ok();
            let used: i64 = row.get(1)?;
            let hash = row.get_ref(2)?.as_blob().ok();
            let packed = row.get_ref(3)?.as_blob().ok();
            let (Some(key), Some(hash), Some(packed)) = (key, hash, packed) else {
                continue;
            };
            let Some(bytes) = opened(hash, packed) else {
                continue;
            };
            // The row's own key is compared with each key asked: a row
            // given for another key is no result of it.
            for &at in run {
                if keys[at].0.as_slice() == key {
                    found.push((at, used, bytes.clone()));
                }
            }
        }
        Ok(found)
    }

    /// Whether the local store holds any result.
    ///
    /// # Cost
    ///
    /// One query, which stops at the first row.
    pub fn has_results(&self) -> bool {
        self.conn
            .query_row("SELECT 1 FROM main.result LIMIT 1", [], |_| Ok(()))
            .is_ok()
    }

    /// Keeps `bytes` as the result of `key`, in place of the one before.
    /// The writer thread hashes, compresses and commits it with a batch;
    /// a batch that cannot be written is dropped.
    ///
    /// # Cost
    ///
    /// A send on a channel; the writer thread is started the first time.
    pub fn keep(&self, key: &Hash, bytes: Vec<u8>) {
        if self.broken.get() {
            return;
        }
        self.writer().send(Job::Keep(*key, bytes));
    }

    /// The writer thread of this connection, started the first time.
    fn writer(&self) -> std::cell::Ref<'_, Writer> {
        if self.writer.borrow().is_none() {
            let writer = Writer::start(
                self.file.clone(),
                self.config.identity,
                self.opened,
                self.config.say,
            );
            *self.writer.borrow_mut() = Some(writer);
        }
        std::cell::Ref::map(self.writer.borrow(), |writer| {
            writer.as_ref().unwrap_or(&NO_WRITER)
        })
    }

    /// Sends the marks of the results read to the writer thread, and waits
    /// until it committed what it holds.
    ///
    /// # Cost
    ///
    /// Nothing with no writer and no mark; else one send, and the wait for
    /// one batch.
    pub(super) fn flush_results(&self) {
        let marks = std::mem::take(&mut *self.result_marks.borrow_mut());
        if marks.is_empty() && self.writer.borrow().is_none() {
            return;
        }
        let writer = self.writer();
        if !marks.is_empty() {
            writer.send(Job::Used(marks));
        }
        let (answer, answered) = mpsc::channel();
        if writer.send(Job::Flush(answer)) {
            let _ = answered.recv();
        }
    }
}

/// A writer with no thread, which drops every job.
static NO_WRITER: Writer = Writer {
    jobs: None,
    thread: None,
};
