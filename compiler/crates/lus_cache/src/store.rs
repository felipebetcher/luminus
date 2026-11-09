//! The SQLite file of a store, its connections, its reads and its batches
//! of writes, and its GC.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use lus_image::hash::Hash;
use rusqlite::{
    Connection, ErrorCode, OpenFlags, OptionalExtension, Transaction, TransactionBehavior, params,
};

use crate::claim::{self, Claimed};
use crate::config::{Config, Mode};
use crate::stat::StatRow;

mod results;
#[cfg(test)]
mod tests;

/// The version of the layout of the file. A change makes a new file, so no
/// reader meets a layout it does not know.
pub const SCHEMA: u32 = 4;

/// How many keys one query asks at most.
pub const AT_ONCE: usize = 256;

/// The sum a row is written with, to find a row whose bytes went wrong on
/// the disk: it is no key, and no one chooses the bytes against it, so a
/// sum of 128 bits that costs a tenth of a key's hash is enough. Two rows of
/// one key with one sum are kept once, which at worst loses one.
pub fn row_sum(bytes: &[u8]) -> [u8; 16] {
    xxhash_rust::xxh3::xxh3_128(bytes).to_le_bytes()
}

/// Seconds in a day: the unit of the dates of use and of the GC.
const DAY: i64 = 86_400;

/// How many days a row, a file of another compiler or a file set aside
/// lives unused before the GC removes it.
pub const KEEP_DAYS: u32 = 30;

/// The bytes the directory of the store may take, its own file and every
/// other: past them the GC removes the rows used longest ago, then the files
/// of other compilers written longest ago.
pub const MAX_BYTES: u64 = 8 << 30;

/// How long a file of another compiler must have gone unwritten for the GC
/// to remove it to bring the directory under its size: a store some process
/// still has open is never removed under it.
const IDLE: Duration = Duration::from_secs(3600);

/// The size of the WAL past which a commit asks for a checkpoint, and past
/// which SQLite cuts the file back after one.
const WAL_LIMIT: u64 = 64 << 20;

/// The bytes of the file SQLite reads through a map of memory in place of
/// a read call: the most it maps, `SQLITE_MAX_MMAP_SIZE`. A run that takes
/// its statements reads most of the file, and a page past the map costs a
/// read call for each page of a long row. The map holds no memory of its
/// own: a page of it is the page of the file in the system's cache.
const MMAP_SIZE: u64 = 0x7fff_0000;

/// The size of a page of a new file. Most rows are longer than a page of
/// the default 4 KiB, and a long row is a chain of pages read one by one;
/// 16 KiB is also the page of memory of the machines that map it most.
const PAGE_SIZE: u32 = 16 << 10;

/// How many prepared statements a connection keeps: one for each store
/// asked, kind of query and size of a run of keys, and the writes.
const STATEMENTS: usize = 256;

/// How long a write waits for the lock of the writer. A batch that waits
/// longer is dropped: the store is never needed for a run to be right, and
/// a run must not wait on another's long write.
const BUSY: Duration = Duration::from_secs(2);

/// The most read-only stores attached. SQLite attaches at most ten files
/// to a connection by default, and the local one is one of them.
const MAX_ATTACHED: usize = 9;

/// The pragmas of every connection. WAL lets readers go on while one
/// writer writes. `synchronous=OFF` syncs nothing: a crash of the system may
/// lose the last commits or break the file, and a broken file is set aside
/// and made anew, while every result read is checked against its hash, so
/// nothing lost is ever read as kept. `page_size` and `auto_vacuum` only
/// take on a new file.
fn pragmas() -> String {
    format!(
        "PRAGMA page_size = {PAGE_SIZE};
         PRAGMA auto_vacuum = INCREMENTAL;
         PRAGMA journal_mode = WAL;
         PRAGMA synchronous = OFF;
         PRAGMA journal_size_limit = {WAL_LIMIT};
         PRAGMA mmap_size = {MMAP_SIZE};"
    )
}

/// The file systems, as `/proc/self/mounts` names them, where a store is
/// not opened: WAL needs memory shared by every process of the file, which
/// one host cannot share with another.
#[cfg(target_os = "linux")]
const NETWORK: &[&str] = &[
    "nfs",
    "nfs4",
    "cifs",
    "smb3",
    "smbfs",
    "ncpfs",
    "afs",
    "ceph",
    "glusterfs",
    "lustre",
    "gpfs",
    "9p",
    "fuse.sshfs",
    "fuse.glusterfs",
    "fuse.s3fs",
    "fuse.rclone",
];

/// Whether a reason why the store is not used was said in this process.
static SAID_OFF: AtomicBool = AtomicBool::new(false);

/// Whether a dropped write was said in this process.
static SAID_DROPPED: AtomicBool = AtomicBool::new(false);

/// What a row is for. The rows of every kind are in one table of the file,
/// and a reader asks the rows of one kind.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Table {
    /// What elaborating a statement made, by the key of the statement.
    Statement,
    /// The record of a module or of a piece of one, by its key: one row a
    /// key, the one written last, which knows the most.
    Module,
    /// What a row of another table holds beside what checks it, by that
    /// row's key, named by its sum from that row and from records: the
    /// terms a statement made, the kernel's bytes of a verdict. A record
    /// reads these and not the reads beside them.
    Entry,
    /// A verdict of the kernel, by the key of what it checked.
    Verdict,
    /// What a whole command wrote, by the key of its arguments: one row a
    /// key, the one written last, which read the files as they are now.
    Run,
}

impl Table {
    /// Whether a row written replaces the other rows of its key.
    fn replaces(self) -> bool {
        matches!(self, Table::Module | Table::Run)
    }

    /// The number of the kind in the column `kind`.
    fn code(self) -> i64 {
        match self {
            Table::Statement => 0,
            Table::Module => 1,
            Table::Verdict => 2,
            Table::Run => 4,
            Table::Entry => 5,
        }
    }
}

/// A row as [`Store::rows`] found it, to mark used.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RowId {
    /// The id of the row.
    id: i64,
    /// Whether the row is in the local store; a row of a read-only store
    /// is never marked.
    local: bool,
    /// When the row was last marked used, in seconds since the epoch.
    used: i64,
}

/// A row: its bytes, and its id to mark it used.
#[derive(Clone, Debug)]
pub struct Row {
    /// Where the row is.
    pub id: RowId,
    /// The bytes, checked against the sum they were written with.
    pub bytes: Vec<u8>,
    /// That sum, which names the row among those of its key.
    pub sum: [u8; 16],
}

/// What a GC removed.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct GcReport {
    /// Rows not used for the days given.
    pub old: u64,
    /// Rows removed, oldest first, to bring the store under its size.
    pub over: u64,
    /// Rows of files not hashed for the days given.
    pub stats: u64,
    /// Blobs no result names any more.
    pub blobs: u64,
    /// Files of the stores of other compilers and files set aside as
    /// broken, not written for the days given or, oldest first, to bring
    /// the directory under its size.
    pub files: u64,
}

/// A connection to a store: the local file, and the read-only stores
/// attached after it. `Send`, not `Sync`: each thread opens its own with
/// [`Store::reopen`].
pub struct Store {
    /// The connection.
    conn: Connection,
    /// What the store was opened with.
    config: Config,
    /// The local file.
    file: PathBuf,
    /// The device and inode of the local file when it was opened, so that a
    /// broken file is set aside only while it is still the one at `file`.
    opened: Option<(u64, u64)>,
    /// The schema names and files of the read-only stores attached, in the
    /// order they are asked.
    attached: Vec<(String, PathBuf)>,
    /// Whether the local file reported itself broken. It is then set aside,
    /// and this connection reads nothing more of it and writes nothing.
    broken: Cell<bool>,
    /// The rows marked used and not written yet, and the keys whose rows
    /// of a kind are.
    marks: RefCell<Vec<RowId>>,
    key_marks: RefCell<Vec<(Table, Hash)>>,
    /// The keys of the results read that were not used today, to mark.
    result_marks: RefCell<Vec<Hash>>,
    /// The thread that writes the results of this connection, once one is
    /// kept.
    writer: RefCell<Option<results::Writer>>,
}

impl Store {
    /// Opens or makes the store of the configured compiler. `None` when the
    /// mode is off, and when the store cannot be had: no directory, a
    /// read-only or network file system, an error of SQLite. Then it says
    /// why on standard error, once in a process, when the configuration
    /// asks. A local file that SQLite finds broken is renamed
    /// `<file>.broken-<ns>` and a new one is made.
    ///
    /// # Cost
    ///
    /// Opening the file, the pragmas, the schema in one short transaction
    /// when the file is new, and one attach for each read-only store.
    pub fn open(config: &Config) -> Option<Store> {
        if config.mode == Mode::Off {
            return None;
        }
        match Store::open_or_why(config) {
            Ok(store) => Some(store),
            Err(why) => {
                if config.say && !SAID_OFF.swap(true, Ordering::Relaxed) {
                    eprintln!("lus: the cache of checking is off: {why}");
                }
                None
            }
        }
    }

    /// Opens the store, or says why not.
    fn open_or_why(config: &Config) -> Result<Store, String> {
        if config.dir.as_os_str().is_empty() {
            return Err("no cache directory; set LUS_CACHE_DIR".to_owned());
        }
        make_dir(&config.dir).map_err(|e| format!("{}: {e}", config.dir.display()))?;
        if let Some(kind) = network_fs(&config.dir) {
            return Err(format!(
                "{} is on a network file system ({kind})",
                config.dir.display()
            ));
        }
        let file = config.dir.join(file_name(&config.identity));
        let conn = match connect(&file, &config.identity) {
            Ok(conn) => conn,
            Err(error) if is_broken(&error) => {
                set_aside(&file);
                connect(&file, &config.identity).map_err(|e| format!("{}: {e}", file.display()))?
            }
            Err(error) => return Err(format!("{}: {error}", file.display())),
        };
        let identity =
            read_identity(&conn, "main").map_err(|e| format!("{}: {e}", file.display()))?;
        if identity != config.identity.0 {
            return Err(format!("{} belongs to another compiler", file.display()));
        }
        let name = file_name(&config.identity);
        let read_only: Vec<PathBuf> = config
            .read_only
            .iter()
            .map(|path| {
                if path.is_file() {
                    path.clone()
                } else {
                    path.join(&name)
                }
            })
            .filter(|path| path.is_file())
            .collect();
        let mut store = Store {
            conn,
            config: config.clone(),
            opened: file_id(&file),
            file,
            attached: Vec::new(),
            broken: Cell::new(false),
            marks: RefCell::new(Vec::new()),
            key_marks: RefCell::new(Vec::new()),
            result_marks: RefCell::new(Vec::new()),
            writer: RefCell::new(None),
        };
        store.attach(&read_only);
        Ok(store)
    }

    /// Another connection to the same files, for another thread: the same
    /// local file, and the read-only stores this one attached, in the same
    /// order. `None` when it cannot be opened; nothing is said, and nothing
    /// is set aside, since the first connection did that.
    ///
    /// # Cost
    ///
    /// As [`Store::open`] on a file that exists.
    pub fn reopen(&self) -> Option<Store> {
        if self.broken.get() {
            return None;
        }
        let conn = connect(&self.file, &self.config.identity).ok()?;
        let read_only: Vec<PathBuf> = self.attached.iter().map(|(_, file)| file.clone()).collect();
        let mut store = Store {
            conn,
            config: self.config.clone(),
            file: self.file.clone(),
            opened: self.opened,
            attached: Vec::new(),
            broken: Cell::new(false),
            marks: RefCell::new(Vec::new()),
            key_marks: RefCell::new(Vec::new()),
            result_marks: RefCell::new(Vec::new()),
            writer: RefCell::new(None),
        };
        store.attach(&read_only);
        Some(store)
    }

    /// Attaches each read-only store of `files` that holds this compiler's
    /// identity, up to [`MAX_ATTACHED`]. A file that cannot be attached is
    /// skipped.
    fn attach(&mut self, files: &[PathBuf]) {
        for file in files {
            if self.attached.len() == MAX_ATTACHED {
                break;
            }
            let Some(uri) = read_only_uri(file) else {
                continue;
            };
            let schema = format!("ro{}", self.attached.len());
            if self
                .conn
                .execute(&format!("ATTACH DATABASE ?1 AS {schema}"), params![uri])
                .is_err()
            {
                continue;
            }
            match read_identity(&self.conn, &schema) {
                Ok(identity) if identity == self.config.identity.0 => {
                    self.attached.push((schema, file.clone()));
                }
                _ => {
                    let _ = self
                        .conn
                        .execute_batch(&format!("DETACH DATABASE {schema}"));
                }
            }
        }
    }

    /// The schemas to ask, local first: each with whether it is the local
    /// one. The local one is left out once it reported itself broken.
    fn schemas(&self) -> impl Iterator<Item = (&str, bool)> {
        let local = (!self.broken.get()).then_some(("main", true));
        local.into_iter().chain(
            self.attached
                .iter()
                .map(|(schema, _)| (schema.as_str(), false)),
        )
    }

    /// The rows of `table` under `key`, oldest first, the local store first
    /// and then each read-only store in order. A row whose bytes do not
    /// match their sum is left out; a store that fails to answer gives
    /// none.
    ///
    /// # Cost
    ///
    /// One indexed query a store, and a hash of the bytes of each row.
    pub fn rows(&self, table: Table, key: &Hash) -> Vec<Row> {
        self.rows_of(table, std::slice::from_ref(key))
            .pop()
            .unwrap_or_default()
    }

    /// The rows of `table` under each of `keys`, as [`Store::rows`] gives
    /// them, in the order of the keys.
    ///
    /// # Cost
    ///
    /// One query for each store and each run of up to [`AT_ONCE`] keys,
    /// in place of one for each key.
    pub fn rows_of(&self, table: Table, keys: &[Hash]) -> Vec<Vec<Row>> {
        let mut out: Vec<Vec<Row>> = keys.iter().map(|_| Vec::new()).collect();
        let mut by_key: BTreeMap<[u8; 32], Vec<usize>> = BTreeMap::new();
        for (at, key) in keys.iter().enumerate() {
            by_key.entry(key.0).or_default().push(at);
        }
        let distinct: Vec<[u8; 32]> = by_key.keys().copied().collect();
        for (schema, local) in self.schemas() {
            let mut found = Vec::new();
            let asked = distinct
                .chunks(AT_ONCE)
                .try_for_each(|run| self.rows_in(schema, local, table, run, &mut found));
            match asked {
                Ok(()) => {
                    found.sort_by_key(|(key, row)| (*key, row.id.id));
                    for (key, row) in found {
                        // A key asked once takes its row; one asked again
                        // takes a copy for each place but the last.
                        let places = by_key.get(&key).map_or(&[][..], Vec::as_slice);
                        if let Some((last, others)) = places.split_last() {
                            for at in others {
                                out[*at].push(row.clone());
                            }
                            out[*last].push(row);
                        }
                    }
                }
                Err(error) if local => self.failed(&error),
                Err(_) => {}
            }
        }
        out
    }

    /// For each key and sum of `named`, the row of `table` that has them,
    /// as [`Store::rows`] gives it, from the first store that holds it: the
    /// row a record names, with no other row of its key read.
    ///
    /// # Cost
    ///
    /// One query for each store asked and each run of up to [`AT_ONCE`]
    /// pairs, each a search of the index on key and sum. A read-only store
    /// is asked only for the pairs the stores before it lack.
    pub fn rows_named(&self, table: Table, named: &[(Hash, [u8; 16])]) -> Vec<Option<Row>> {
        let mut out: Vec<Option<Row>> = named.iter().map(|_| None).collect();
        let mut by_pair: BTreeMap<([u8; 32], [u8; 16]), Vec<usize>> = BTreeMap::new();
        for (at, (key, sum)) in named.iter().enumerate() {
            by_pair.entry((key.0, *sum)).or_default().push(at);
        }
        for (schema, local) in self.schemas() {
            let asked: Vec<([u8; 32], [u8; 16])> = by_pair.keys().copied().collect();
            if asked.is_empty() {
                break;
            }
            let mut found = Vec::new();
            let result = asked
                .chunks(AT_ONCE)
                .try_for_each(|run| self.named_in(schema, local, table, run, &mut found));
            match result {
                Ok(()) => {
                    for (key, row) in found {
                        // A pair asked once takes its row; one asked again
                        // takes a copy for each place but the last.
                        let Some(places) = by_pair.remove(&(key, row.sum)) else {
                            continue;
                        };
                        if let Some((last, others)) = places.split_last() {
                            for at in others {
                                out[*at] = Some(row.clone());
                            }
                            out[*last] = Some(row);
                        }
                    }
                }
                Err(error) if local => self.failed(&error),
                Err(_) => {}
            }
        }
        out
    }

    /// The rows of `table` with the keys and sums `run` in one store, with
    /// their keys, added to `found`.
    fn named_in(
        &self,
        schema: &str,
        local: bool,
        table: Table,
        run: &[([u8; 32], [u8; 16])],
        found: &mut Vec<([u8; 32], Row)>,
    ) -> rusqlite::Result<()> {
        // As in `rows_in`: one statement for each size of a run, a short
        // run asking its last pair again.
        let size = run.len().next_power_of_two();
        let pairs = vec!["(?, ?)"; size].join(", ");
        let sql = format!(
            "SELECT key, id, sum, bytes, used FROM {schema}.row
             WHERE kind = ? AND (key, sum) IN (VALUES {pairs})"
        );
        let mut statement = self.conn.prepare_cached(&sql)?;
        let last = run.last().copied().unwrap_or(([0; 32], [0; 16]));
        let kind = table.code();
        let mut asked: Vec<&dyn rusqlite::ToSql> = Vec::with_capacity(1 + 2 * size);
        asked.push(&kind);
        for at in 0..size {
            let (key, sum) = run.get(at).unwrap_or(&last);
            asked.push(key);
            asked.push(sum);
        }
        let rows = statement.query_map(asked.as_slice(), read_row)?;
        for each in rows {
            if let Some((key, row)) = each?.and_then(|read| checked(read, local)) {
                found.push((key, row));
            }
        }
        Ok(())
    }

    /// The rows of `table` under the keys `run` in one store, with their
    /// keys, added to `found` oldest first.
    fn rows_in(
        &self,
        schema: &str,
        local: bool,
        table: Table,
        run: &[[u8; 32]],
        found: &mut Vec<([u8; 32], Row)>,
    ) -> rusqlite::Result<()> {
        // One statement for each store and size of a run: a run shorter
        // than the size asks its last key again.
        let size = run.len().next_power_of_two();
        let marks = vec!["?"; size].join(", ");
        // No order is asked of the query: sorting a run of keys would copy
        // every row into a sorter. The rows of one key are sorted after.
        let sql = format!(
            "SELECT key, id, sum, bytes, used FROM {schema}.row
             WHERE kind = ? AND key IN ({marks})"
        );
        let mut statement = self.conn.prepare_cached(&sql)?;
        let last = run.last().copied().unwrap_or([0; 32]);
        let kind = table.code();
        let mut asked: Vec<&dyn rusqlite::ToSql> = Vec::with_capacity(1 + size);
        asked.push(&kind);
        asked.extend((0..size).map(|at| run.get(at).unwrap_or(&last) as &dyn rusqlite::ToSql));
        let rows = statement.query_map(asked.as_slice(), read_row)?;
        for each in rows {
            if let Some((key, row)) = each?.and_then(|read| checked(read, local)) {
                found.push((key, row));
            }
        }
        Ok(())
    }

    /// Whether any store holds a row of `table`.
    ///
    /// # Cost
    ///
    /// One indexed query a store asked, which stops at the first row.
    pub fn has_rows(&self, table: Table) -> bool {
        for (schema, local) in self.schemas() {
            let sql = format!("SELECT 1 FROM {schema}.row WHERE kind = ?1 LIMIT 1");
            let found = self
                .conn
                .prepare_cached(&sql)
                .and_then(|mut statement| statement.exists(params![table.code()]));
            match found {
                Ok(true) => return true,
                Ok(false) => {}
                Err(error) => {
                    if local {
                        self.failed(&error);
                    }
                }
            }
        }
        false
    }

    /// What the local store knows of the file at `path`, an absolute path.
    /// The read-only stores are not asked: their rows are of another
    /// machine's files.
    ///
    /// # Cost
    ///
    /// One indexed query.
    pub fn stat(&self, path: &str) -> Option<StatRow> {
        if self.broken.get() {
            return None;
        }
        let found = self
            .conn
            .prepare_cached(
                "SELECT dev, ino, size, mtime_ns, ctime_ns, hash, written_ns
                 FROM main.stat WHERE path = ?1",
            )
            .and_then(|mut statement| {
                statement
                    .query_row(params![path], |row| {
                        Ok((
                            row.get::<_, i64>(0)?,
                            row.get::<_, i64>(1)?,
                            row.get::<_, i64>(2)?,
                            row.get::<_, i64>(3)?,
                            row.get::<_, i64>(4)?,
                            row.get::<_, Vec<u8>>(5)?,
                            row.get::<_, i64>(6)?,
                        ))
                    })
                    .optional()
            });
        match found {
            Ok(Some((dev, ino, size, mtime_ns, ctime_ns, hash, written_ns))) => {
                let hash = Hash(<[u8; 32]>::try_from(hash.as_slice()).ok()?);
                Some(StatRow {
                    path: path.to_owned(),
                    dev: dev as u64,
                    ino: ino as u64,
                    size: size as u64,
                    mtime_ns,
                    ctime_ns,
                    hash,
                    written_ns,
                })
            }
            Ok(None) => None,
            Err(error) => {
                self.failed(&error);
                None
            }
        }
    }

    /// A batch of writes, committed at once by [`Write::commit`]. A batch
    /// dropped without a commit writes nothing.
    ///
    /// # Cost
    ///
    /// Constant: the writes are held in memory until the commit.
    pub fn write(&self) -> Write<'_> {
        Write {
            store: self,
            rows: Vec::new(),
            stats: Vec::new(),
        }
    }

    /// Marks `rows` used now. The marks are written by [`Store::flush`] or
    /// when the store is dropped, and only for the rows not marked in the
    /// last day, so a run that finds what it marked yesterday writes
    /// nothing. A row of a read-only store is never marked.
    ///
    /// # Cost
    ///
    /// Constant a row.
    pub fn used(&self, rows: &[RowId]) {
        let now = now_secs();
        let mut marks = self.marks.borrow_mut();
        marks.extend(
            rows.iter()
                .filter(|row| row.local && now.saturating_sub(row.used) >= DAY),
        );
    }

    /// Marks `row` used as [`Store::used`] does, and when it is marked, the
    /// rows of `table` under `keys` with it: the rows a record stands for
    /// and never reads live as long as the record.
    ///
    /// # Cost
    ///
    /// Constant when `row` is not marked; else a copy of `keys`.
    pub fn used_along(&self, row: RowId, table: Table, keys: &[Hash]) {
        if !row.local || now_secs().saturating_sub(row.used) < DAY {
            return;
        }
        self.marks.borrow_mut().push(row);
        let mut key_marks = self.key_marks.borrow_mut();
        key_marks.extend(keys.iter().map(|key| (table, *key)));
    }

    /// Writes the marks of [`Store::used`] and [`Store::used_along`], in one
    /// transaction. Marks that cannot be written are dropped.
    ///
    /// # Cost
    ///
    /// Nothing with no marks; else one write transaction, one update a row
    /// or a key.
    pub fn flush(&self) {
        self.flush_results();
        let mut marks = std::mem::take(&mut *self.marks.borrow_mut());
        let mut keys = std::mem::take(&mut *self.key_marks.borrow_mut());
        if (marks.is_empty() && keys.is_empty()) || self.broken.get() {
            return;
        }
        marks.sort_by_key(|row| row.id);
        marks.dedup_by_key(|row| row.id);
        keys.sort_by_key(|(table, key)| (table.code(), key.0));
        keys.dedup();
        if let Err(error) = self.mark(&marks, &keys, now_secs()) {
            self.dropped(&error);
        }
    }

    /// Writes the date `now` on `marks`, and on the rows under `keys` not
    /// marked in the last day.
    fn mark(&self, marks: &[RowId], keys: &[(Table, Hash)], now: i64) -> rusqlite::Result<()> {
        let transaction = Transaction::new_unchecked(&self.conn, TransactionBehavior::Immediate)?;
        {
            let mut statement =
                transaction.prepare_cached("UPDATE main.row SET used = ?1 WHERE id = ?2")?;
            for row in marks {
                statement.execute(params![now, row.id])?;
            }
            let mut statement = transaction.prepare_cached(
                "UPDATE main.row SET used = ?1 WHERE kind = ?2 AND key = ?3 AND used < ?4",
            )?;
            for (table, key) in keys {
                statement.execute(params![now, table.code(), key.0, now - DAY])?;
            }
        }
        transaction.commit()
    }

    /// The lock of work in progress on `key`. See [`Claimed`].
    ///
    /// # Cost
    ///
    /// One open of a lock file and one `try_lock`.
    pub fn claim(&self, key: &Hash) -> Claimed {
        claim::claim(&self.config.dir, key)
    }

    /// Removes the rows not used for `days`, then the rows used longest ago
    /// while the bytes of the rows pass `max_bytes`, the rows of files not
    /// hashed for `days`, then the files of other compilers' stores and the
    /// files set aside as broken: those not written for `days`, then those
    /// written longest ago while the directory passes `max_bytes`. Runs at
    /// most once a day unless `force`, and only in a process that finds the
    /// lock of the GC free without waiting. `None` when it did not run.
    ///
    /// # Cost
    ///
    /// One write transaction: a delete by the index of dates, a sum of the
    /// sizes of the rows, and when they pass `max_bytes`, a walk of the
    /// index of dates that stops at the bytes to remove. Then an
    /// incremental vacuum, and a listing of the directory.
    pub fn gc(&self, days: u32, max_bytes: u64, force: bool) -> Option<GcReport> {
        if self.broken.get() {
            return None;
        }
        let _lock = claim::gc_lock(&self.config.dir)?;
        let now = now_secs();
        if !force {
            let last = self
                .conn
                .query_row("SELECT value FROM main.meta WHERE name = 'gc'", [], |row| {
                    row.get::<_, i64>(0)
                })
                .optional();
            match last {
                Ok(Some(last)) if now.saturating_sub(last) < DAY => return None,
                Ok(_) => {}
                Err(error) => {
                    self.failed(&error);
                    return None;
                }
            }
        }
        let mut report = match self.collect(now, days, max_bytes) {
            Ok(report) => report,
            Err(error) => {
                self.dropped(&error);
                return None;
            }
        };
        let _ = self
            .conn
            .execute_batch("PRAGMA main.incremental_vacuum; PRAGMA main.wal_checkpoint(PASSIVE);");
        report.files = remove_files(&self.config.dir, &self.file, days, max_bytes);
        Some(report)
    }

    /// The deletions of the GC, in one transaction.
    fn collect(&self, now: i64, days: u32, max_bytes: u64) -> rusqlite::Result<GcReport> {
        let cutoff = now.saturating_sub(i64::from(days).saturating_mul(DAY));
        let mut report = GcReport::default();
        let transaction = Transaction::new_unchecked(&self.conn, TransactionBehavior::Immediate)?;
        let removed =
            transaction.execute("DELETE FROM main.row WHERE used < ?1", params![cutoff])?;
        let results =
            transaction.execute("DELETE FROM main.result WHERE used < ?1", params![cutoff])?;
        report.old = (removed + results) as u64;
        // `length` of a blob reads the header of its record, not its bytes.
        let total: i64 = transaction.query_row(
            "SELECT coalesce(sum(length(bytes)), 0) FROM main.row",
            [],
            |row| row.get(0),
        )?;
        let blobs: i64 = transaction.query_row(
            "SELECT coalesce(sum(length(bytes)), 0) FROM main.blob",
            [],
            |row| row.get(0),
        )?;
        let total = total + blobs;
        let limit = i64::try_from(max_bytes).unwrap_or(i64::MAX);
        if total > limit {
            let mut over = total - limit;
            let mut doomed = Vec::new();
            {
                let mut oldest = transaction
                    .prepare("SELECT id, length(bytes) FROM main.row ORDER BY used, id")?;
                let mut rows = oldest.query([])?;
                while over > 0
                    && let Some(row) = rows.next()?
                {
                    doomed.push(row.get::<_, i64>(0)?);
                    over -= row.get::<_, i64>(1)?;
                }
            }
            let mut delete = transaction.prepare_cached("DELETE FROM main.row WHERE id = ?1")?;
            for id in &doomed {
                delete.execute(params![id])?;
            }
            report.over = doomed.len() as u64;
            // The results used longest ago go next, each counted by the
            // bytes of its blob, which another result may share: the
            // blobs no result names go after.
            if over > 0 {
                let mut doomed = Vec::new();
                {
                    let mut oldest = transaction.prepare(
                        "SELECT r.key, length(b.bytes) FROM main.result AS r
                         JOIN main.blob AS b ON b.hash = r.blob ORDER BY r.used",
                    )?;
                    let mut rows = oldest.query([])?;
                    while over > 0
                        && let Some(row) = rows.next()?
                    {
                        doomed.push(row.get::<_, Vec<u8>>(0)?);
                        over -= row.get::<_, i64>(1)?;
                    }
                }
                let mut delete =
                    transaction.prepare_cached("DELETE FROM main.result WHERE key = ?1")?;
                for key in &doomed {
                    delete.execute(params![key])?;
                }
                report.over += doomed.len() as u64;
            }
        }
        let orphans = transaction.execute(
            "DELETE FROM main.blob WHERE NOT EXISTS
             (SELECT 1 FROM main.result WHERE result.blob = blob.hash)",
            [],
        )?;
        report.blobs = orphans as u64;
        let stats = transaction.execute(
            "DELETE FROM main.stat WHERE written_ns < ?1",
            params![cutoff.saturating_mul(1_000_000_000)],
        )?;
        report.stats = stats as u64;
        transaction.execute(
            "INSERT OR REPLACE INTO main.meta(name, value) VALUES ('gc', ?1)",
            params![now],
        )?;
        transaction.commit()?;
        Ok(report)
    }

    /// Commits `batch` in one transaction, then checkpoints a WAL grown
    /// past its limit.
    fn commit_batch(&self, batch: &Write<'_>) -> rusqlite::Result<()> {
        let now = now_secs();
        let transaction = Transaction::new_unchecked(&self.conn, TransactionBehavior::Immediate)?;
        {
            let mut others = transaction.prepare_cached(
                "DELETE FROM main.row WHERE kind = ?1 AND key = ?2 AND sum != ?3",
            )?;
            // A row written again is used now: a record written now may
            // name it, and the GC must not remove it before the record.
            let mut insert = transaction.prepare_cached(
                "INSERT INTO main.row(kind, key, sum, bytes, used) VALUES (?1, ?2, ?3, ?4, ?5)
                 ON CONFLICT(kind, key, sum) DO UPDATE SET used = excluded.used",
            )?;
            for (table, key, bytes) in &batch.rows {
                let sum = row_sum(bytes);
                if table.replaces() {
                    others.execute(params![table.code(), key.0, sum])?;
                }
                insert.execute(params![table.code(), key.0, sum, bytes, now])?;
            }
        }
        {
            let mut statement = transaction.prepare_cached(
                "INSERT OR REPLACE INTO main.stat
                 (path, dev, ino, size, mtime_ns, ctime_ns, hash, written_ns)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
            )?;
            for row in &batch.stats {
                statement.execute(params![
                    row.path,
                    row.dev as i64,
                    row.ino as i64,
                    row.size as i64,
                    row.mtime_ns,
                    row.ctime_ns,
                    row.hash.0,
                    row.written_ns
                ])?;
            }
        }
        transaction.commit()?;
        let wal = with_suffix(&self.file, "-wal");
        if fs::metadata(&wal).is_ok_and(|meta| meta.len() > WAL_LIMIT) {
            let _ = self
                .conn
                .execute_batch("PRAGMA main.wal_checkpoint(PASSIVE);");
        }
        Ok(())
    }

    /// Notes an error of the local file: a file that says it is broken is
    /// set aside, while it is still the file this connection opened, so
    /// that the next process makes a new one.
    fn failed(&self, error: &rusqlite::Error) {
        if !is_broken(error) || self.broken.replace(true) {
            return;
        }
        if self.opened.is_some() && file_id(&self.file) == self.opened {
            set_aside(&self.file);
        }
    }

    /// Notes a write that was dropped, and says so once in a process.
    fn dropped(&self, error: &rusqlite::Error) {
        self.failed(error);
        if self.config.say && !SAID_DROPPED.swap(true, Ordering::Relaxed) {
            eprintln!("lus: the cache of checking dropped a write: {error}");
        }
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        self.flush();
    }
}

/// A batch of writes to the local store, held in memory until
/// [`Write::commit`].
pub struct Write<'s> {
    /// The store written.
    store: &'s Store,
    /// The rows: kind, key, bytes.
    rows: Vec<(Table, Hash, Vec<u8>)>,
    /// The rows of files.
    stats: Vec<StatRow>,
}

impl Write<'_> {
    /// A row of `table` under `key`. A row with the same bytes under the
    /// same key is not written twice, and is marked used now; a row of
    /// [`Table::Module`] or [`Table::Run`] takes the place of the others of
    /// its key.
    ///
    /// # Cost
    ///
    /// A copy of `bytes`.
    pub fn row(&mut self, table: Table, key: &Hash, bytes: &[u8]) {
        self.rows.push((table, *key, bytes.to_vec()));
    }

    /// The row of a file, in place of the one at its path.
    ///
    /// # Cost
    ///
    /// A copy of `row`.
    pub fn stat(&mut self, row: &StatRow) {
        self.stats.push(row.clone());
    }

    /// Writes the batch in one `BEGIN IMMEDIATE` transaction. False when it
    /// could not be written, and then nothing of it is; never a panic. The
    /// writer waits up to [`BUSY`] for another writer, then drops the batch.
    ///
    /// # Cost
    ///
    /// One write transaction, a hash of each row's bytes, and an index
    /// update a row.
    pub fn commit(self) -> bool {
        if self.rows.is_empty() && self.stats.is_empty() {
            return true;
        }
        let store = self.store;
        if store.broken.get() {
            return false;
        }
        match store.commit_batch(&self) {
            Ok(()) => true,
            Err(error) => {
                store.dropped(&error);
                false
            }
        }
    }
}

/// A row as a query of `key, id, sum, bytes, used` reads it.
type ReadRow = ([u8; 32], i64, [u8; 16], Vec<u8>, i64);

/// Reads a row of a query of `key, id, sum, bytes, used`: `None` when its
/// key or its sum is not of its size.
fn read_row(row: &rusqlite::Row<'_>) -> rusqlite::Result<Option<ReadRow>> {
    let key = row.get_ref(0)?.as_blob().ok();
    let key = key.and_then(|key| <[u8; 32]>::try_from(key).ok());
    let sum = row.get_ref(2)?.as_blob().ok();
    let sum = sum.and_then(|sum| <[u8; 16]>::try_from(sum).ok());
    let (Some(key), Some(sum)) = (key, sum) else {
        return Ok(None);
    };
    Ok(Some((key, row.get(1)?, sum, row.get(3)?, row.get(4)?)))
}

/// The row read, when its bytes match their sum.
fn checked(read: ReadRow, local: bool) -> Option<([u8; 32], Row)> {
    let (key, id, sum, bytes, used) = read;
    let id = RowId { id, local, used };
    (row_sum(&bytes) == sum).then_some((key, Row { id, bytes, sum }))
}

/// The name of the local file of the compiler `identity`.
fn file_name(identity: &Hash) -> String {
    format!("{}-{SCHEMA}.db", &identity.to_hex()[..16])
}

/// Waits for a lock another connection holds, the `count`-th time for one
/// lock: true to try again. SQLite's own wait adds up the sleeps it asks
/// for, and a sleep of a process the system runs in the background may last
/// several times as long: the wait is bounded by the clock instead, at
/// [`BUSY`] from the first try.
fn wait_busy(count: i32) -> bool {
    thread_local! {
        static SINCE: Cell<Option<Instant>> = const { Cell::new(None) };
    }
    let now = Instant::now();
    let since = SINCE.with(|since| {
        if count == 0 || since.get().is_none() {
            since.set(Some(now));
        }
        since.get().unwrap_or(now)
    });
    let Some(left) = BUSY.checked_sub(now.duration_since(since)) else {
        return false;
    };
    // Short sleeps first, as SQLite's own: most locks are let go soon.
    let step = match count {
        0..=3 => Duration::from_millis(1),
        4..=7 => Duration::from_millis(10),
        _ => Duration::from_millis(50),
    };
    std::thread::sleep(step.min(left));
    true
}

/// Opens `file` read and write, sets the pragmas, and makes the schema if
/// it is not there.
fn connect(file: &Path, identity: &Hash) -> rusqlite::Result<Connection> {
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE
        | OpenFlags::SQLITE_OPEN_CREATE
        | OpenFlags::SQLITE_OPEN_URI
        | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let conn = Connection::open_with_flags(file, flags)?;
    conn.busy_handler(Some(wait_busy))?;
    conn.set_prepared_statement_cache_capacity(STATEMENTS);
    conn.execute_batch(&pragmas())?;
    // A file SQLite opened read only, as on a read-only file system, is
    // no store: nothing could be kept.
    let mode: String = conn.query_row("PRAGMA main.journal_mode", [], |row| row.get(0))?;
    if !mode.eq_ignore_ascii_case("wal") || conn.is_readonly("main")? {
        return Err(rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_READONLY),
            Some("the store cannot be written".to_owned()),
        ));
    }
    let made: Option<i64> = conn
        .query_row(
            "SELECT 1 FROM main.sqlite_master WHERE name = 'meta'",
            [],
            |row| row.get(0),
        )
        .optional()?;
    if made.is_none() {
        make_schema(&conn, identity)?;
    }
    Ok(conn)
}

/// Makes the tables of a new file, in one transaction, so that a second
/// process that makes them at once waits and then finds them.
fn make_schema(conn: &Connection, identity: &Hash) -> rusqlite::Result<()> {
    let transaction = Transaction::new_unchecked(conn, TransactionBehavior::Immediate)?;
    transaction.execute_batch(
        "CREATE TABLE IF NOT EXISTS main.meta(name TEXT PRIMARY KEY, value) WITHOUT ROWID;
         CREATE TABLE IF NOT EXISTS main.row(
             id INTEGER PRIMARY KEY, kind INTEGER NOT NULL, key BLOB NOT NULL,
             sum BLOB NOT NULL, bytes BLOB NOT NULL, used INTEGER NOT NULL,
             UNIQUE(kind, key, sum));
         CREATE INDEX IF NOT EXISTS main.row_used ON row(used);
         CREATE TABLE IF NOT EXISTS main.result(
             key BLOB PRIMARY KEY, blob BLOB NOT NULL, used INTEGER NOT NULL) WITHOUT ROWID;
         CREATE INDEX IF NOT EXISTS main.result_used ON result(used);
         CREATE INDEX IF NOT EXISTS main.result_blob ON result(blob);
         CREATE TABLE IF NOT EXISTS main.blob(hash BLOB PRIMARY KEY, bytes BLOB NOT NULL) WITHOUT ROWID;
         CREATE TABLE IF NOT EXISTS main.stat(
             path TEXT PRIMARY KEY, dev INTEGER NOT NULL, ino INTEGER NOT NULL,
             size INTEGER NOT NULL, mtime_ns INTEGER NOT NULL, ctime_ns INTEGER NOT NULL,
             hash BLOB NOT NULL, written_ns INTEGER NOT NULL) WITHOUT ROWID;",
    )?;
    transaction.execute(
        "INSERT OR IGNORE INTO main.meta(name, value)
         VALUES ('schema', ?1), ('identity', ?2), ('made', ?3)",
        params![i64::from(SCHEMA), identity.0, now_secs()],
    )?;
    transaction.commit()
}

/// The identity a store's `meta` holds, in the attached schema `schema`.
fn read_identity(conn: &Connection, schema: &str) -> rusqlite::Result<Vec<u8>> {
    conn.query_row(
        &format!("SELECT value FROM {schema}.meta WHERE name = 'identity'"),
        [],
        |row| row.get(0),
    )
}

/// Whether an error says the file is not a sound database.
fn is_broken(error: &rusqlite::Error) -> bool {
    matches!(
        error.sqlite_error_code(),
        Some(ErrorCode::DatabaseCorrupt | ErrorCode::NotADatabase)
    )
}

/// Renames a broken file, and its WAL and shared memory, to
/// `<name>.broken-<ns>`, so that the next open makes a new file and the
/// broken one stays to be looked at, until the GC removes it.
fn set_aside(file: &Path) {
    let stamp = format!(".broken-{}", now_ns());
    for suffix in ["", "-wal", "-shm"] {
        let from = with_suffix(file, suffix);
        if from.exists() {
            let mut to = from.clone().into_os_string();
            to.push(&stamp);
            let _ = fs::rename(&from, PathBuf::from(to));
        }
    }
}

/// `file` with `suffix` added to its name.
fn with_suffix(file: &Path, suffix: &str) -> PathBuf {
    let mut name: OsString = file.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

/// The device and inode of `file`, where the platform has them.
fn file_id(file: &Path) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::metadata(file).ok()?;
        Some((meta.dev(), meta.ino()))
    }
    #[cfg(not(unix))]
    {
        let _ = file;
        None
    }
}

/// The URI that attaches `file` read only and immutable: SQLite then takes
/// no lock and reads no WAL, so the file must be one no process writes,
/// checkpointed whole, as a store is once its last connection closed.
fn read_only_uri(file: &Path) -> Option<String> {
    let file = std::path::absolute(file).ok()?;
    let text = file.to_str()?;
    let mut uri = String::from("file:");
    if cfg!(windows) {
        uri.push('/');
    }
    for byte in text.bytes() {
        match byte {
            b'\\' if cfg!(windows) => uri.push('/'),
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                uri.push(char::from(byte));
            }
            b':' if cfg!(windows) => uri.push(':'),
            _ => uri.push_str(&format!("%{byte:02X}")),
        }
    }
    uri.push_str("?mode=ro&immutable=1");
    Some(uri)
}

/// Makes `dir` and its parents, readable by this user only: only this
/// user's processes write the local store.
pub(crate) fn make_dir(dir: &Path) -> io::Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(dir)
}

/// The kind of the network file system `dir` is on, if it is on one, from
/// the deepest mount that holds it.
#[cfg(target_os = "linux")]
fn network_fs(dir: &Path) -> Option<String> {
    let dir = fs::canonicalize(dir).ok()?;
    let mounts = fs::read_to_string("/proc/self/mounts").ok()?;
    let mut deepest: Option<(usize, &str)> = None;
    for line in mounts.lines() {
        let mut fields = line.split(' ');
        let (Some(_), Some(point), Some(kind)) = (fields.next(), fields.next(), fields.next())
        else {
            continue;
        };
        let point = unescape_mount(point);
        // A later mount on the same point hides the earlier one.
        if dir.starts_with(&point) && deepest.is_none_or(|(depth, _)| point.len() >= depth) {
            deepest = Some((point.len(), kind));
        }
    }
    let (_, kind) = deepest?;
    NETWORK.contains(&kind).then(|| kind.to_owned())
}

/// The kind of the file system `dir` is on, as `statfs` names it, when it
/// is not local: the system clears `MNT_LOCAL` on NFS, SMB, AFP, WebDAV and
/// every other file system served by another host.
#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
fn network_fs(dir: &Path) -> Option<String> {
    use std::os::unix::ffi::OsStrExt;
    let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).ok()?;
    let mut info = std::mem::MaybeUninit::<libc::statfs>::uninit();
    // SAFETY: `path` is a string that ends in a NUL and lives through the
    // call, and `info` is memory of the size of the `statfs` it writes.
    let failed = unsafe { libc::statfs(path.as_ptr(), info.as_mut_ptr()) } != 0;
    if failed {
        return None;
    }
    // SAFETY: `statfs` gave 0, so it wrote the whole struct.
    let info = unsafe { info.assume_init() };
    if info.f_flags & (libc::MNT_LOCAL as u32) != 0 {
        return None;
    }
    let name: Vec<u8> = info
        .f_fstypename
        .iter()
        .take_while(|c| **c != 0)
        .map(|c| *c as u8)
        .collect();
    Some(String::from_utf8_lossy(&name).into_owned())
}

/// No network file system is told apart on other platforms.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn network_fs(_dir: &Path) -> Option<String> {
    None
}

/// A mount point as `/proc/self/mounts` writes it, with its octal escapes
/// (`\040` for a space) read back.
#[cfg(target_os = "linux")]
fn unescape_mount(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let octal = bytes
            .get(i + 1..i + 4)
            .filter(|d| bytes[i] == b'\\' && d.iter().all(|digit| (b'0'..=b'7').contains(digit)));
        match octal {
            Some(digits) => {
                let value = digits
                    .iter()
                    .fold(0u32, |n, digit| n * 8 + u32::from(digit - b'0'));
                out.push(u8::try_from(value).unwrap_or(b'?'));
                i += 4;
            }
            None => {
                out.push(bytes[i]);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// A file of the directory of a store that the GC may remove: a store of
/// another compiler with its WAL and shared memory, or a file set aside as
/// broken.
struct Removable {
    /// The files, the store's own first.
    paths: Vec<PathBuf>,
    /// Their bytes together.
    bytes: u64,
    /// When the last of them was written; the epoch when none says.
    written: SystemTime,
}

/// Removes the stores of other compilers and the files set aside as broken
/// that `dir` holds: first those not written for `days`, then those written
/// longest ago while the files of `dir`, `own` among them, pass `max_bytes`,
/// as long as they were not written for [`IDLE`]. `own` is never removed.
/// Gives how many stores and broken files went.
///
/// A store's time is that of its WAL, which every commit writes, or of the
/// file when it has none: the last connection to a store checkpoints and
/// removes its WAL.
fn remove_files(dir: &Path, own: &Path, days: u32, max_bytes: u64) -> u64 {
    let age = Duration::from_secs(u64::from(days).saturating_mul(DAY as u64));
    let now = SystemTime::now();
    let cutoff = now.checked_sub(age).unwrap_or(UNIX_EPOCH);
    let idle = now.checked_sub(IDLE).unwrap_or(UNIX_EPOCH);
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    let mut total: u64 = 0;
    let mut kept: Vec<Removable> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        let Some(at) = name.find(".db") else {
            continue;
        };
        if !is_store_name(&name[..at + 3]) {
            continue;
        }
        let broken = name.contains(".broken-");
        // The WAL and shared memory of a store go with it.
        if !broken && name.len() != at + 3 {
            continue;
        }
        let paths = if broken {
            vec![path]
        } else {
            ["", "-wal", "-shm"]
                .iter()
                .map(|suffix| with_suffix(&path, suffix))
                .collect()
        };
        let metas: Vec<fs::Metadata> = paths
            .iter()
            .filter_map(|path| fs::metadata(path).ok())
            .collect();
        let bytes = metas.iter().map(fs::Metadata::len).sum::<u64>();
        total = total.saturating_add(bytes);
        if paths[0] == own {
            continue;
        }
        let written = metas
            .iter()
            .filter_map(|meta| meta.modified().ok())
            .max()
            .unwrap_or(UNIX_EPOCH);
        kept.push(Removable {
            paths,
            bytes,
            written,
        });
    }
    kept.sort_by_key(|file| file.written);
    let mut removed = 0;
    for file in kept {
        let old = file.written < cutoff;
        let over = total > max_bytes && file.written < idle;
        if !old && !over {
            continue;
        }
        // The WAL and shared memory first: a store whose file went first
        // would leave them to a new file of the same name.
        for path in file.paths.iter().rev() {
            let _ = fs::remove_file(path);
        }
        if !file.paths[0].exists() {
            removed += 1;
            total = total.saturating_sub(file.bytes);
        }
    }
    removed
}

/// Whether `name` is the name of a store's file: 16 hexadecimal digits, a
/// dash, the schema, `.db`.
fn is_store_name(name: &str) -> bool {
    let Some(stem) = name.strip_suffix(".db") else {
        return false;
    };
    let Some((identity, schema)) = stem.split_once('-') else {
        return false;
    };
    identity.len() == 16
        && identity.bytes().all(|b| b.is_ascii_hexdigit())
        && !schema.is_empty()
        && schema.bytes().all(|b| b.is_ascii_digit())
}

/// Now, in seconds since the epoch; zero with a clock before it.
fn now_secs() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| {
            i64::try_from(since.as_secs()).unwrap_or(i64::MAX)
        })
}

/// Now, in nanoseconds since the epoch; zero with a clock before it.
pub(crate) fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| {
            i64::try_from(since.as_nanos()).unwrap_or(i64::MAX)
        })
}
