//! The SQLite file of a store, its connections, its reads and its batches
//! of writes, and its GC.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use lus_image::hash::{Hash, hash_bytes};
use rusqlite::{
    Connection, ErrorCode, OpenFlags, OptionalExtension, Transaction, TransactionBehavior, params,
};

use crate::claim::{self, Claimed};
use crate::config::{Config, Mode};
use crate::stat::StatRow;

#[cfg(test)]
mod tests;

/// The version of the layout of the file. A change makes a new file, so no
/// reader meets a layout it does not know.
pub const SCHEMA: u32 = 2;

/// How many keys one query asks at most.
pub const AT_ONCE: usize = 256;

/// The sum a row is written with, to find a row whose bytes went wrong on
/// the disk: it is no key, and no one chooses the bytes against it, so a
/// sum of 128 bits that costs a tenth of a key's hash is enough. Two rows of
/// one key with one sum are kept once, which at worst loses one.
pub fn row_sum(bytes: &[u8]) -> [u8; 16] {
    xxhash_rust::xxh3::xxh3_128(bytes).to_le_bytes()
}

/// The context of the hash of the bytes of a piece.
const PIECE: &str = "luminus cache 1 piece";

/// Seconds in a day: the unit of the dates of use and of the GC.
const DAY: i64 = 86_400;

/// The size of the WAL past which a commit asks for a checkpoint.
const WAL_LIMIT: u64 = 64 << 20;

/// How long a write waits for the lock of the writer.
const BUSY: Duration = Duration::from_secs(30);

/// The most read-only stores attached. SQLite attaches at most ten files
/// to a connection by default, and the local one is one of them.
const MAX_ATTACHED: usize = 9;

/// The pragmas of every connection. WAL lets readers go on while one
/// writer writes. `synchronous=NORMAL` may lose the last commits on a power
/// loss, never break the file. `auto_vacuum` only takes on a new file.
const PRAGMAS: &str = "
    PRAGMA auto_vacuum = INCREMENTAL;
    PRAGMA journal_mode = WAL;
    PRAGMA synchronous = NORMAL;
    PRAGMA journal_size_limit = 67108864;
    PRAGMA mmap_size = 268435456;
";

/// The file systems, as `/proc/self/mounts` names them, where a store is
/// not opened: WAL needs memory shared by every process of the file, which
/// one host cannot share with another.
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

/// A table of rows.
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
    /// A decided hole, by the key of its problem.
    Hole,
    /// What a whole command wrote, by the key of its arguments.
    Run,
}

impl Table {
    /// Every table.
    pub const ALL: [Table; 6] = [
        Table::Statement,
        Table::Module,
        Table::Entry,
        Table::Verdict,
        Table::Hole,
        Table::Run,
    ];

    /// The name of the table in SQL.
    fn name(self) -> &'static str {
        match self {
            Table::Statement => "statement",
            Table::Module => "module",
            Table::Entry => "entry",
            Table::Verdict => "verdict",
            Table::Hole => "hole",
            Table::Run => "run",
        }
    }

    /// Whether a row written replaces the other rows of its key.
    fn replaces(self) -> bool {
        matches!(self, Table::Module)
    }

    /// The number of the table in `uses`.
    fn code(self) -> i64 {
        match self {
            Table::Statement => 0,
            Table::Module => 1,
            Table::Verdict => 2,
            Table::Hole => 3,
            Table::Run => 4,
            Table::Entry => 5,
        }
    }
}

/// A row as [`Store::rows`] found it, to mark used.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RowId {
    /// The table of the row.
    table: Table,
    /// The id of the row in its table.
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
    /// Pieces no row used any more.
    pub pieces: u64,
    /// Rows of files not hashed for the days given.
    pub stats: u64,
    /// Files of the stores of other compilers not used for the days
    /// given, and files set aside as broken.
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
    /// of a table are.
    marks: RefCell<Vec<RowId>>,
    key_marks: RefCell<Vec<(Table, Hash)>>,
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
            "SELECT key, id, sum, bytes, used FROM {schema}.{}
             WHERE (key, sum) IN (VALUES {pairs})",
            table.name()
        );
        let mut statement = self.conn.prepare_cached(&sql)?;
        let last = run.last().copied().unwrap_or(([0; 32], [0; 16]));
        let mut asked: Vec<&[u8]> = Vec::with_capacity(2 * size);
        for at in 0..size {
            let (key, sum) = run.get(at).unwrap_or(&last);
            asked.push(&key[..]);
            asked.push(&sum[..]);
        }
        let rows = statement.query_map(rusqlite::params_from_iter(asked), read_row)?;
        for each in rows {
            if let Some((key, row)) = each?.and_then(|read| checked(read, table, local)) {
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
        // One statement for each store, table and size of a run: a run
        // shorter than the size asks its last key again.
        let size = run.len().next_power_of_two();
        let marks = vec!["?"; size].join(", ");
        // No order is asked of the query: sorting a run of keys would copy
        // every row into a sorter. The rows of one key are sorted after.
        let sql = format!(
            "SELECT key, id, sum, bytes, used FROM {schema}.{} WHERE key IN ({marks})",
            table.name()
        );
        let mut statement = self.conn.prepare_cached(&sql)?;
        let last = run.last().copied().unwrap_or([0; 32]);
        let asked: Vec<&[u8]> = (0..size)
            .map(|at| run.get(at).map_or(&last[..], |key| &key[..]))
            .collect();
        let rows = statement.query_map(rusqlite::params_from_iter(asked), read_row)?;
        for each in rows {
            if let Some((key, row)) = each?.and_then(|read| checked(read, table, local)) {
                found.push((key, row));
            }
        }
        Ok(())
    }

    /// The bytes of the piece of `hash`, from the first store that holds
    /// them whole: bytes that do not hash to `hash` are passed over.
    ///
    /// # Cost
    ///
    /// One indexed query a store asked, and a hash of the bytes found.
    pub fn piece(&self, hash: &Hash) -> Option<Vec<u8>> {
        for (schema, local) in self.schemas() {
            let sql = format!("SELECT bytes FROM {schema}.piece WHERE hash = ?1");
            let found = self.conn.prepare_cached(&sql).and_then(|mut statement| {
                statement
                    .query_row(params![hash.0], |row| row.get::<_, Vec<u8>>(0))
                    .optional()
            });
            match found {
                Ok(Some(bytes)) if piece_hash(&bytes) == *hash => return Some(bytes),
                Ok(_) => {}
                Err(error) => {
                    if local {
                        self.failed(&error);
                    }
                }
            }
        }
        None
    }

    /// Whether some store holds the piece of `hash`. Its bytes are not read
    /// nor checked.
    ///
    /// # Cost
    ///
    /// One indexed query a store asked.
    pub fn has_piece(&self, hash: &Hash) -> bool {
        for (schema, local) in self.schemas() {
            let sql = format!("SELECT 1 FROM {schema}.piece WHERE hash = ?1");
            let found = self
                .conn
                .prepare_cached(&sql)
                .and_then(|mut statement| statement.exists(params![hash.0]));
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

    /// Whether any store holds a row of `table`.
    ///
    /// # Cost
    ///
    /// One query a store asked, which stops at the first row.
    pub fn has_rows(&self, table: Table) -> bool {
        for (schema, local) in self.schemas() {
            let sql = format!("SELECT 1 FROM {schema}.{} LIMIT 1", table.name());
            let found = self
                .conn
                .prepare_cached(&sql)
                .and_then(|mut statement| statement.exists(params![]));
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
            pieces: Vec::new(),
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
        let mut marks = std::mem::take(&mut *self.marks.borrow_mut());
        let mut keys = std::mem::take(&mut *self.key_marks.borrow_mut());
        if (marks.is_empty() && keys.is_empty()) || self.broken.get() {
            return;
        }
        marks.sort_by_key(|row| (row.table.code(), row.id));
        marks.dedup_by_key(|row| (row.table.code(), row.id));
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
        for table in Table::ALL {
            let sql = format!("UPDATE main.{} SET used = ?1 WHERE id = ?2", table.name());
            let mut statement = transaction.prepare_cached(&sql)?;
            for row in marks.iter().filter(|row| row.table == table) {
                statement.execute(params![now, row.id])?;
            }
            let sql = format!(
                "UPDATE main.{} SET used = ?1 WHERE key = ?2 AND used < ?3",
                table.name()
            );
            let mut statement = transaction.prepare_cached(&sql)?;
            for (_, key) in keys.iter().filter(|(of, _)| *of == table) {
                statement.execute(params![now, key.0, now - DAY])?;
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

    /// Removes the rows not used for `days`, then the oldest rows while the
    /// bytes of rows and pieces pass `max_bytes`, then the pieces no row
    /// uses, the rows of files not hashed for `days`, and the files of the
    /// stores of other compilers not written for `days`. Runs at most once
    /// a day unless `force`, and only in a process that finds the lock of
    /// the GC free without waiting. `None` when it did not run.
    ///
    /// The size counts a row's bytes only as rows go, not the pieces they
    /// free, so it may remove more rows than it needed to.
    ///
    /// # Cost
    ///
    /// One write transaction that reads the id, date and size of every
    /// row, then an incremental vacuum.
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
        report.files = remove_old_files(&self.config.dir, &self.file, days);
        Some(report)
    }

    /// The deletions of the GC, in one transaction.
    fn collect(&self, now: i64, days: u32, max_bytes: u64) -> rusqlite::Result<GcReport> {
        let cutoff = now.saturating_sub(i64::from(days).saturating_mul(DAY));
        let mut report = GcReport::default();
        let transaction = Transaction::new_unchecked(&self.conn, TransactionBehavior::Immediate)?;
        for table in Table::ALL {
            let name = table.name();
            transaction.execute(
                &format!(
                    "DELETE FROM main.uses WHERE row_table = ?1
                     AND row_id IN (SELECT id FROM main.{name} WHERE used < ?2)"
                ),
                params![table.code(), cutoff],
            )?;
            let removed = transaction.execute(
                &format!("DELETE FROM main.{name} WHERE used < ?1"),
                params![cutoff],
            )?;
            report.old += removed as u64;
        }
        let mut total: i64 = transaction.query_row(
            "SELECT coalesce(sum(length(bytes)), 0) FROM main.piece",
            [],
            |row| row.get(0),
        )?;
        let mut all: Vec<(i64, Table, i64, i64)> = Vec::new();
        for table in Table::ALL {
            let sql = format!("SELECT used, id, length(bytes) FROM main.{}", table.name());
            let mut statement = transaction.prepare(&sql)?;
            let found = statement.query_map([], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, i64>(1)?,
                    row.get::<_, i64>(2)?,
                ))
            })?;
            for each in found {
                let (used, id, length) = each?;
                total = total.saturating_add(length);
                all.push((used, table, id, length));
            }
        }
        let limit = i64::try_from(max_bytes).unwrap_or(i64::MAX);
        if total > limit {
            all.sort_by_key(|&(used, table, id, _)| (used, table.code(), id));
            for (_, table, id, length) in all {
                if total <= limit {
                    break;
                }
                transaction.execute(
                    "DELETE FROM main.uses WHERE row_table = ?1 AND row_id = ?2",
                    params![table.code(), id],
                )?;
                transaction.execute(
                    &format!("DELETE FROM main.{} WHERE id = ?1", table.name()),
                    params![id],
                )?;
                total -= length;
                report.over += 1;
            }
        }
        let pieces = transaction.execute(
            "DELETE FROM main.piece WHERE hash NOT IN (SELECT piece FROM main.uses)",
            [],
        )?;
        report.pieces = pieces as u64;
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
            let mut statement = transaction
                .prepare_cached("INSERT OR IGNORE INTO main.piece(hash, bytes) VALUES (?1, ?2)")?;
            for (hash, bytes) in &batch.pieces {
                statement.execute(params![hash.0, bytes])?;
            }
        }
        for (table, key, bytes, pieces) in &batch.rows {
            let sum = row_sum(bytes);
            if table.replaces() {
                let name = table.name();
                transaction
                    .prepare_cached(&format!(
                        "DELETE FROM main.uses WHERE row_table = ?1 AND row_id IN
                         (SELECT id FROM main.{name} WHERE key = ?2 AND sum != ?3)"
                    ))?
                    .execute(params![table.code(), key.0, sum])?;
                transaction
                    .prepare_cached(&format!(
                        "DELETE FROM main.{name} WHERE key = ?1 AND sum != ?2"
                    ))?
                    .execute(params![key.0, sum])?;
            }
            let sql = format!(
                "INSERT OR IGNORE INTO main.{}(key, sum, bytes, used) VALUES (?1, ?2, ?3, ?4)",
                table.name()
            );
            let added = transaction
                .prepare_cached(&sql)?
                .execute(params![key.0, sum, bytes, now])?;
            if added == 1 {
                let id = transaction.last_insert_rowid();
                let mut statement = transaction.prepare_cached(
                    "INSERT INTO main.uses(row_table, row_id, piece) VALUES (?1, ?2, ?3)",
                )?;
                for piece in pieces {
                    statement.execute(params![table.code(), id, piece.0])?;
                }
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
    /// The rows: table, key, bytes, pieces used.
    rows: Vec<(Table, Hash, Vec<u8>, Vec<Hash>)>,
    /// The pieces, by hash.
    pieces: Vec<(Hash, Vec<u8>)>,
    /// The rows of files.
    stats: Vec<StatRow>,
}

impl Write<'_> {
    /// A row of `table` under `key`, with the pieces it uses, which the GC
    /// keeps while the row lives. A row with the same bytes under the same
    /// key is not written twice; a row of [`Table::Module`] takes the place
    /// of the others of its key. The pieces should be written in the same
    /// batch or be in the store: a piece no row uses is removed by the GC.
    ///
    /// # Cost
    ///
    /// A copy of `bytes` and `pieces`.
    pub fn row(&mut self, table: Table, key: &Hash, bytes: &[u8], pieces: &[Hash]) {
        self.rows
            .push((table, *key, bytes.to_vec(), pieces.to_vec()));
    }

    /// The piece `bytes` under its hash. `hash` must be
    /// [`piece_hash`]`(bytes)`; a piece under another hash is not written.
    ///
    /// # Cost
    ///
    /// A hash and a copy of `bytes`.
    pub fn piece(&mut self, hash: &Hash, bytes: &[u8]) {
        if piece_hash(bytes) == *hash {
            self.pieces.push((*hash, bytes.to_vec()));
        }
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
    /// writer waits up to 30 s for another writer.
    ///
    /// # Cost
    ///
    /// One write transaction, a hash of each row's bytes, and an index
    /// update a row, piece and use.
    pub fn commit(self) -> bool {
        if self.rows.is_empty() && self.pieces.is_empty() && self.stats.is_empty() {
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
fn checked(read: ReadRow, table: Table, local: bool) -> Option<([u8; 32], Row)> {
    let (key, id, sum, bytes, used) = read;
    let id = RowId {
        table,
        id,
        local,
        used,
    };
    (row_sum(&bytes) == sum).then_some((key, Row { id, bytes, sum }))
}

/// The hash of the bytes of a piece, which a piece is stored under.
///
/// # Cost
///
/// A BLAKE3 hash of `bytes`.
pub fn piece_hash(bytes: &[u8]) -> Hash {
    hash_bytes(PIECE, bytes)
}

/// The name of the local file of the compiler `identity`.
fn file_name(identity: &Hash) -> String {
    format!("{}-{SCHEMA}.db", &identity.to_hex()[..16])
}

/// Opens `file` read and write, sets the pragmas, and makes the schema if
/// it is not there.
fn connect(file: &Path, identity: &Hash) -> rusqlite::Result<Connection> {
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE
        | OpenFlags::SQLITE_OPEN_CREATE
        | OpenFlags::SQLITE_OPEN_URI
        | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let conn = Connection::open_with_flags(file, flags)?;
    conn.busy_timeout(BUSY)?;
    conn.execute_batch(PRAGMAS)?;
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
    let mut sql = String::from(
        "CREATE TABLE IF NOT EXISTS main.meta(name TEXT PRIMARY KEY, value) WITHOUT ROWID;
         CREATE TABLE IF NOT EXISTS main.piece(hash BLOB PRIMARY KEY, bytes BLOB NOT NULL);
         CREATE TABLE IF NOT EXISTS main.uses(
             row_table INTEGER NOT NULL, row_id INTEGER NOT NULL, piece BLOB NOT NULL);
         CREATE INDEX IF NOT EXISTS main.uses_row ON uses(row_table, row_id);
         CREATE INDEX IF NOT EXISTS main.uses_piece ON uses(piece);
         CREATE TABLE IF NOT EXISTS main.stat(
             path TEXT PRIMARY KEY, dev INTEGER NOT NULL, ino INTEGER NOT NULL,
             size INTEGER NOT NULL, mtime_ns INTEGER NOT NULL, ctime_ns INTEGER NOT NULL,
             hash BLOB NOT NULL, written_ns INTEGER NOT NULL) WITHOUT ROWID;",
    );
    for table in Table::ALL {
        let name = table.name();
        sql.push_str(&format!(
            "CREATE TABLE IF NOT EXISTS main.{name}(
                 id INTEGER PRIMARY KEY, key BLOB NOT NULL, sum BLOB NOT NULL,
                 bytes BLOB NOT NULL, used INTEGER NOT NULL);
             CREATE UNIQUE INDEX IF NOT EXISTS main.{name}_sum ON {name}(key, sum);"
        ));
    }
    transaction.execute_batch(&sql)?;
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

/// No network file system is told apart on other platforms.
#[cfg(not(target_os = "linux"))]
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

/// Removes the files of `dir` that are stores of other compilers not
/// written for `days`, with their WAL and shared memory, and the files set
/// aside as broken that are as old. `own` is never removed. Gives how many
/// stores and broken files went.
fn remove_old_files(dir: &Path, own: &Path, days: u32) -> u64 {
    let age = Duration::from_secs(u64::from(days).saturating_mul(DAY as u64));
    let Some(cutoff) = SystemTime::now().checked_sub(age) else {
        return 0;
    };
    let old = |path: &Path| match fs::metadata(path).and_then(|meta| meta.modified()) {
        Ok(modified) => modified < cutoff,
        Err(_) => true,
    };
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    let mut removed = 0;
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
        if name.contains(".broken-") {
            if old(&path) && fs::remove_file(&path).is_ok() {
                removed += 1;
            }
        } else if name.len() == at + 3 && path != own {
            let wal = with_suffix(&path, "-wal");
            if old(&path) && old(&wal) {
                let _ = fs::remove_file(&wal);
                let _ = fs::remove_file(with_suffix(&path, "-shm"));
                if fs::remove_file(&path).is_ok() {
                    removed += 1;
                }
            }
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
