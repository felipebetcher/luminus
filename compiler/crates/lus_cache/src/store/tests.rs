use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::time::Duration;

use lus_image::hash::{Hash, hash_bytes};

use super::*;
use crate::claim::Claimed;
use crate::stat::{stat_of, still};

/// A directory of its own for one test, removed when the test ends.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "lus_cache-{}-{name}-{n}-{}",
            std::process::id(),
            now_ns()
        ));
        let _ = fs::remove_dir_all(&dir);
        Scratch(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn identity() -> Hash {
    hash_bytes("luminus test identity", b"compiler")
}

fn config(dir: &Path) -> Config {
    Config {
        mode: Mode::On,
        dir: dir.to_path_buf(),
        identity: identity(),
        read_only: Vec::new(),
        say: false,
    }
}

fn key(n: u8) -> Hash {
    hash_bytes("luminus test key", &[n])
}

fn open(dir: &Path) -> Store {
    Store::open(&config(dir)).expect("the store opens")
}

fn bytes_of(rows: &[Row]) -> Vec<Vec<u8>> {
    rows.iter().map(|row| row.bytes.clone()).collect()
}

/// A connection of its own to the local file, to change what the store
/// cannot be asked to.
fn raw(store: &Store) -> Connection {
    let conn = Connection::open(&store.file).expect("the file opens");
    conn.busy_timeout(Duration::from_secs(30))
        .expect("a busy timeout");
    conn
}

#[test]
fn rows_round_trip() {
    let scratch = Scratch::new("round");
    {
        let store = open(scratch.path());
        let mut write = store.write();
        write.row(Table::Statement, &key(1), b"one");
        assert!(write.commit());
        assert_eq!(
            bytes_of(&store.rows(Table::Statement, &key(1))),
            [b"one".to_vec()]
        );
        assert!(store.rows(Table::Module, &key(1)).is_empty());
        assert!(store.rows(Table::Statement, &key(2)).is_empty());
    }
    let store = open(scratch.path());
    assert_eq!(
        bytes_of(&store.rows(Table::Statement, &key(1))),
        [b"one".to_vec()]
    );
}

#[test]
fn several_rows_under_a_key_come_oldest_first() {
    let scratch = Scratch::new("several");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"a");
    assert!(write.commit());
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"b");
    write.row(Table::Verdict, &key(1), b"c");
    write.row(Table::Verdict, &key(2), b"other");
    assert!(write.commit());
    assert_eq!(
        bytes_of(&store.rows(Table::Verdict, &key(1))),
        [b"a".to_vec(), b"b".to_vec(), b"c".to_vec()]
    );
}

#[test]
fn many_keys_are_asked_at_once_each_with_its_rows() {
    let scratch = Scratch::new("many");
    let store = open(scratch.path());
    let mut write = store.write();
    for n in 0..=255u8 {
        write.row(Table::Verdict, &key(n), &[n]);
    }
    write.row(Table::Verdict, &key(7), b"later");
    assert!(write.commit());
    // More keys than one query asks, one asked twice, one with no row.
    let mut keys: Vec<Hash> = (0..=255u8).map(key).collect();
    keys.extend([key(7), hash_bytes("luminus test key", b"none")]);
    let found = store.rows_of(Table::Verdict, &keys);
    assert_eq!(found.len(), keys.len());
    assert_eq!(bytes_of(&found[3]), [vec![3]]);
    assert_eq!(bytes_of(&found[7]), [vec![7], b"later".to_vec()]);
    assert_eq!(bytes_of(&found[256]), [vec![7], b"later".to_vec()]);
    assert!(found[257].is_empty());
}

#[test]
fn a_row_written_twice_is_kept_once() {
    let scratch = Scratch::new("twice");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"same");
    write.row(Table::Verdict, &key(1), b"same");
    assert!(write.commit());
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"same");
    write.row(Table::Verdict, &key(2), b"same");
    assert!(write.commit());
    assert_eq!(store.rows(Table::Verdict, &key(1)).len(), 1);
    assert_eq!(store.rows(Table::Verdict, &key(2)).len(), 1);
}

#[test]
fn a_row_is_asked_by_its_key_and_its_sum() {
    let scratch = Scratch::new("named");
    let store = open(scratch.path());
    let mut write = store.write();
    for n in 0..=255u8 {
        write.row(Table::Verdict, &key(n), &[n]);
    }
    write.row(Table::Verdict, &key(7), b"later");
    assert!(write.commit());
    // More pairs than one query asks, one asked twice, one of a key with
    // another sum, one of no key.
    let mut named: Vec<(Hash, [u8; 16])> = (0..=255u8).map(|n| (key(n), row_sum(&[n]))).collect();
    named.push((key(7), row_sum(b"later")));
    named.push((key(3), row_sum(&[3])));
    named.push((key(3), row_sum(b"other")));
    named.push((hash_bytes("luminus test key", b"none"), row_sum(&[0])));
    let found = store.rows_named(Table::Verdict, &named);
    assert_eq!(found.len(), named.len());
    let bytes = |at: usize| found[at].as_ref().map(|row| row.bytes.clone());
    assert_eq!(bytes(7), Some(vec![7]));
    assert_eq!(bytes(255), Some(vec![255]));
    assert_eq!(bytes(256), Some(b"later".to_vec()));
    assert_eq!(bytes(257), Some(vec![3]));
    assert_eq!(bytes(3), Some(vec![3]));
    assert_eq!(bytes(258), None);
    assert_eq!(bytes(259), None);
}

#[test]
fn a_record_written_takes_the_place_of_the_one_before() {
    let scratch = Scratch::new("record");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Module, &key(1), b"first");
    write.row(Table::Module, &key(2), b"other");
    assert!(write.commit());
    let mut write = store.write();
    write.row(Table::Module, &key(1), b"second");
    assert!(write.commit());
    assert_eq!(
        bytes_of(&store.rows(Table::Module, &key(1))),
        [b"second".to_vec()]
    );
    assert_eq!(
        bytes_of(&store.rows(Table::Module, &key(2))),
        [b"other".to_vec()]
    );
    // The same record again leaves it as it is.
    let mut write = store.write();
    write.row(Table::Module, &key(1), b"second");
    assert!(write.commit());
    assert_eq!(store.rows(Table::Module, &key(1)).len(), 1);
}

#[test]
fn a_changed_row_is_left_out() {
    let scratch = Scratch::new("changed");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Module, &key(1), b"kept");
    assert!(write.commit());
    raw(&store)
        .execute("UPDATE row SET bytes = x'00'", [])
        .expect("the row is changed");
    assert!(store.rows(Table::Module, &key(1)).is_empty());
}

#[test]
fn a_read_only_store_is_asked_after_the_local_one() {
    let shipped = Scratch::new("shipped");
    let local = Scratch::new("local");
    {
        let store = open(shipped.path());
        let mut write = store.write();
        write.row(Table::Statement, &key(1), b"shipped");
        assert!(write.commit());
    }
    let mut with = config(local.path());
    with.read_only = vec![shipped.path().to_path_buf()];
    let store = Store::open(&with).expect("the store opens");
    assert_eq!(store.attached.len(), 1);
    let rows = store.rows(Table::Statement, &key(1));
    assert_eq!(bytes_of(&rows), [b"shipped".to_vec()]);

    let mut write = store.write();
    write.row(Table::Statement, &key(1), b"local");
    assert!(write.commit());
    let rows = store.rows(Table::Statement, &key(1));
    assert_eq!(bytes_of(&rows), [b"local".to_vec(), b"shipped".to_vec()]);
    let ids: Vec<RowId> = rows.iter().map(|row| row.id).collect();
    store.used(&ids);
    assert!(store.marks.borrow().iter().all(|row| row.local));

    let other = store.reopen().expect("a second connection");
    assert_eq!(other.attached.len(), 1);
    assert_eq!(other.rows(Table::Statement, &key(1)).len(), 2);
}

#[test]
fn a_read_only_store_of_another_compiler_is_not_attached() {
    let shipped = Scratch::new("foreign");
    let local = Scratch::new("foreign-local");
    let mut foreign = config(shipped.path());
    foreign.identity = hash_bytes("luminus test identity", b"another");
    drop(Store::open(&foreign).expect("the store opens"));
    let file = shipped.path().join(file_name(&foreign.identity));
    let mut with = config(local.path());
    with.read_only = vec![file];
    let store = Store::open(&with).expect("the store opens");
    assert!(store.attached.is_empty());
}

#[test]
fn two_threads_write_at_once() {
    let scratch = Scratch::new("threads");
    let store = open(scratch.path());
    let one = store.reopen().expect("a second connection");
    let two = store.reopen().expect("a third connection");
    let writer = |store: Store, n: u8| {
        move || {
            for i in 0..50u8 {
                let mut write = store.write();
                write.row(Table::Statement, &key(n), &[n, i]);
                assert!(write.commit());
            }
        }
    };
    thread::scope(|scope| {
        scope.spawn(writer(one, 1));
        scope.spawn(writer(two, 2));
    });
    assert_eq!(store.rows(Table::Statement, &key(1)).len(), 50);
    assert_eq!(store.rows(Table::Statement, &key(2)).len(), 50);
}

#[test]
fn a_claim_is_held_and_waited_for() {
    let scratch = Scratch::new("claim");
    let store = open(scratch.path());
    let Claimed::Mine(claim) = store.claim(&key(1)) else {
        panic!("a free lock is taken");
    };
    let Claimed::Busy(waiter) = store.claim(&key(1)) else {
        panic!("a held lock is busy");
    };
    assert!(!waiter.wait(Duration::from_millis(20)));
    let Claimed::Busy(waiter) = store.claim(&key(1)) else {
        panic!("a held lock is busy");
    };
    let holder = thread::spawn(move || {
        thread::sleep(Duration::from_millis(50));
        drop(claim);
    });
    assert!(waiter.wait(Duration::from_secs(10)));
    holder.join().expect("the holder ends");
    assert!(matches!(store.claim(&key(1)), Claimed::Mine(_)));
}

#[test]
fn a_broken_file_is_replaced() {
    let scratch = Scratch::new("broken");
    make_dir(scratch.path()).expect("the directory is made");
    let file = scratch.path().join(file_name(&identity()));
    fs::write(&file, vec![0xab; 8192]).expect("the file is written");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Statement, &key(1), b"new");
    assert!(write.commit());
    assert_eq!(store.rows(Table::Statement, &key(1)).len(), 1);
    let aside = fs::read_dir(scratch.path())
        .expect("the directory is read")
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().contains(".broken-"))
        .count();
    assert_eq!(aside, 1);
}

#[test]
fn gc_removes_what_was_not_used() {
    let scratch = Scratch::new("gc-age");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Statement, &key(1), b"old");
    write.row(Table::Statement, &key(2), b"new");
    assert!(write.commit());
    raw(&store)
        .execute(
            "UPDATE row SET used = used - ?1 WHERE key = ?2",
            params![40 * DAY, key(1).0],
        )
        .expect("the row is aged");

    let report = store.gc(30, u64::MAX, true).expect("the GC runs");
    assert_eq!(report.old, 1);
    assert_eq!(report.over, 0);
    assert!(store.rows(Table::Statement, &key(1)).is_empty());
    assert_eq!(store.rows(Table::Statement, &key(2)).len(), 1);
    assert_eq!(store.gc(30, u64::MAX, false), None);
}

#[test]
fn a_row_written_again_is_used_again() {
    let scratch = Scratch::new("renewed");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Entry, &key(1), b"entry");
    assert!(write.commit());
    raw(&store)
        .execute("UPDATE row SET used = used - ?1", params![40 * DAY])
        .expect("the row is aged");
    let mut write = store.write();
    write.row(Table::Entry, &key(1), b"entry");
    assert!(write.commit());
    let report = store.gc(30, u64::MAX, true).expect("the GC runs");
    assert_eq!(report.old, 0);
    assert_eq!(store.rows(Table::Entry, &key(1)).len(), 1);
}

#[test]
fn a_run_keeps_its_latest_row() {
    let scratch = Scratch::new("run");
    let store = open(scratch.path());
    for bytes in [b"first", b"later"] {
        let mut write = store.write();
        write.row(Table::Run, &key(1), bytes);
        assert!(write.commit());
    }
    assert_eq!(
        bytes_of(&store.rows(Table::Run, &key(1))),
        [b"later".to_vec()]
    );
}

#[test]
fn a_write_while_another_holds_the_lock_is_dropped_soon() {
    let scratch = Scratch::new("busy");
    let store = open(scratch.path());
    let conn = raw(&store);
    conn.execute_batch("BEGIN IMMEDIATE")
        .expect("the lock of the writer is taken");
    let start = std::time::Instant::now();
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"late");
    assert!(!write.commit());
    assert!(start.elapsed() < BUSY + Duration::from_secs(2));
    conn.execute_batch("ROLLBACK").expect("the lock is let go");
    assert!(store.rows(Table::Verdict, &key(1)).is_empty());
}

#[test]
fn gc_removes_the_oldest_past_the_size() {
    let scratch = Scratch::new("gc-size");
    let store = open(scratch.path());
    let mut write = store.write();
    for n in 1..=3u8 {
        write.row(Table::Module, &key(n), &[n; 1000]);
    }
    assert!(write.commit());
    let conn = raw(&store);
    for n in 1..=3u8 {
        conn.execute(
            "UPDATE row SET used = used - ?1 WHERE key = ?2",
            params![i64::from(4 - n) * DAY, key(n).0],
        )
        .expect("the row is aged");
    }
    drop(conn);

    let report = store.gc(30, 2500, true).expect("the GC runs");
    assert_eq!(report.old, 0);
    assert_eq!(report.over, 1);
    assert!(store.rows(Table::Module, &key(1)).is_empty());
    assert_eq!(store.rows(Table::Module, &key(2)).len(), 1);
    assert_eq!(store.rows(Table::Module, &key(3)).len(), 1);
}

#[test]
fn the_rows_a_record_names_are_marked_with_it() {
    let scratch = Scratch::new("along");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Module, &key(0), b"record");
    write.row(Table::Statement, &key(1), b"named");
    write.row(Table::Statement, &key(2), b"other");
    assert!(write.commit());
    let record = |store: &Store| store.rows(Table::Module, &key(0))[0].id;
    let used = |store: &Store, n: u8| store.rows(Table::Statement, &key(n))[0].id.used;
    // A record marked in the last day marks nothing with it.
    store.used_along(record(&store), Table::Statement, &[key(1)]);
    assert!(store.key_marks.borrow().is_empty());

    raw(&store)
        .execute(
            "UPDATE row SET used = used - ?1 WHERE kind = ?2",
            params![2 * DAY, Table::Module.code()],
        )
        .expect("the record is aged");
    raw(&store)
        .execute(
            "UPDATE row SET used = used - ?1 WHERE kind = ?2",
            params![2 * DAY, Table::Statement.code()],
        )
        .expect("the rows are aged");
    store.used_along(record(&store), Table::Statement, &[key(1)]);
    store.flush();
    assert!(now_secs() - record(&store).used < DAY);
    assert!(now_secs() - used(&store, 1) < DAY);
    assert!(now_secs() - used(&store, 2) >= 2 * DAY);
}

#[test]
fn marks_are_written_once_a_day() {
    let scratch = Scratch::new("marks");
    let store = open(scratch.path());
    let mut write = store.write();
    write.row(Table::Verdict, &key(1), b"row");
    assert!(write.commit());
    let ids: Vec<RowId> = store
        .rows(Table::Verdict, &key(1))
        .iter()
        .map(|row| row.id)
        .collect();
    store.used(&ids);
    assert!(store.marks.borrow().is_empty());

    raw(&store)
        .execute("UPDATE row SET used = used - ?1", params![2 * DAY])
        .expect("the row is aged");
    let ids: Vec<RowId> = store
        .rows(Table::Verdict, &key(1))
        .iter()
        .map(|row| row.id)
        .collect();
    store.used(&ids);
    store.used(&ids);
    assert_eq!(store.marks.borrow().len(), 2);
    store.flush();
    assert!(store.marks.borrow().is_empty());
    let used = store.rows(Table::Verdict, &key(1))[0].id.used;
    assert!(now_secs() - used < DAY);
}

#[test]
fn a_file_row_stands_while_the_file_is_unchanged() {
    let scratch = Scratch::new("stat");
    make_dir(scratch.path()).expect("the directory is made");
    let path = scratch.path().join("file.lus");
    fs::write(&path, b"one").expect("the file is written");
    let mut row = stat_of(&path).expect("the file is read");
    row.hash = hash_bytes("luminus test file", b"one");
    assert!(
        !still(&row, &row),
        "a row written as its file changed is racy"
    );
    row.written_ns = row.mtime_ns + 3_000_000_000;
    assert!(still(&row, &row));
    let mut grown = row.clone();
    grown.size += 1;
    assert!(!still(&row, &grown));

    let store = open(scratch.path());
    let mut write = store.write();
    write.stat(&row);
    assert!(write.commit());
    assert_eq!(store.stat(&row.path), Some(row.clone()));
    assert_eq!(store.stat("/nowhere"), None);
}

#[test]
fn an_off_mode_opens_nothing() {
    let scratch = Scratch::new("off");
    let mut off = config(scratch.path());
    off.mode = Mode::Off;
    assert!(Store::open(&off).is_none());
    assert!(!scratch.path().exists());
}

#[test]
fn names_of_stores_are_told_apart() {
    assert!(is_store_name(&file_name(&identity())));
    assert!(!is_store_name("notes.db"));
    assert!(!is_store_name("0123456789abcdef-.db"));
}

#[test]
fn the_files_of_other_compilers_go_oldest_first_past_the_size() {
    let scratch = Scratch::new("gc-files");
    make_dir(scratch.path()).expect("the directory is made");
    let store = |n: u8| {
        let name = file_name(&hash_bytes("luminus test identity", &[n]));
        scratch.path().join(name)
    };
    let written = |path: &Path, hours: u64| {
        let file = fs::File::options()
            .write(true)
            .open(path)
            .expect("the file opens");
        file.set_modified(SystemTime::now() - Duration::from_secs(hours * 3600))
            .expect("the time is set");
    };
    let wal = |n: u8| with_suffix(&store(n), "-wal");
    for n in 0..=3u8 {
        fs::write(store(n), vec![0; 1000]).expect("the file is written");
    }
    fs::write(wal(2), vec![0; 500]).expect("the WAL is written");
    // The oldest first: 1, then 2 by its WAL, then 3, written in the last
    // hour, which stays whatever the size. 0 is the store's own.
    written(&store(0), 50);
    written(&store(1), 5);
    written(&store(2), 9);
    written(&wal(2), 4);

    assert_eq!(remove_files(scratch.path(), &store(0), 30, 2500 + 1000), 1);
    assert!(!store(1).exists());
    assert!(store(2).exists());
    assert_eq!(remove_files(scratch.path(), &store(0), 30, 0), 1);
    assert!(!store(2).exists());
    assert!(!wal(2).exists());
    assert!(store(3).exists());
    assert!(store(0).exists());
    // Past the days given a file goes whatever the size.
    written(&store(3), 2);
    assert_eq!(remove_files(scratch.path(), &store(0), 0, u64::MAX), 1);
    assert!(store(0).exists());
}

#[test]
fn a_file_with_no_inode_is_read_again() {
    let scratch = Scratch::new("no-inode");
    make_dir(scratch.path()).expect("the directory is made");
    let path = scratch.path().join("file.lus");
    fs::write(&path, b"one").expect("the file is written");
    let mut row = stat_of(&path).expect("the file is read");
    row.written_ns = row.mtime_ns + 3_000_000_000;
    assert!(still(&row, &row));
    let (mut no_inode, mut no_ctime) = (row.clone(), row.clone());
    no_inode.ino = 0;
    no_ctime.ctime_ns = 0;
    assert!(!still(&no_inode, &no_inode));
    assert!(!still(&no_ctime, &no_ctime));
}

#[test]
fn a_result_kept_is_read_back_after_a_flush() {
    let scratch = Scratch::new("result");
    let store = open(scratch.path());
    assert_eq!(store.result(&key(1)), None);
    store.keep(&key(1), b"one".to_vec());
    store.keep(&key(2), vec![7; 100_000]);
    store.flush();
    assert_eq!(store.result(&key(1)), Some(b"one".to_vec()));
    let found = store.results(&[key(2), key(3), key(1), key(2)]);
    assert_eq!(found[0].as_deref(), Some(&[7u8; 100_000][..]));
    assert_eq!(found[1], None);
    assert_eq!(found[2].as_deref(), Some(&b"one"[..]));
    assert_eq!(found[0], found[3]);
    let packed: i64 = raw(&store)
        .query_row("SELECT max(length(bytes)) FROM blob", [], |row| row.get(0))
        .expect("the blobs are there");
    assert!(packed < 10_000, "a blob is compressed");
}

#[test]
fn a_result_is_written_by_a_store_dropped_without_a_flush() {
    let scratch = Scratch::new("result-drop");
    open(scratch.path()).keep(&key(1), b"one".to_vec());
    assert_eq!(open(scratch.path()).result(&key(1)), Some(b"one".to_vec()));
}

#[test]
fn two_results_of_one_value_share_one_blob_and_a_new_one_replaces_the_old() {
    let scratch = Scratch::new("result-share");
    let store = open(scratch.path());
    store.keep(&key(1), b"same".to_vec());
    store.keep(&key(2), b"same".to_vec());
    store.flush();
    let count = |table: &str| -> i64 {
        raw(&store)
            .query_row(&format!("SELECT count(*) FROM {table}"), [], |row| {
                row.get(0)
            })
            .expect("a count")
    };
    assert_eq!((count("result"), count("blob")), (2, 1));
    store.keep(&key(1), b"other".to_vec());
    store.flush();
    assert_eq!(store.result(&key(1)), Some(b"other".to_vec()));
    assert_eq!(store.result(&key(2)), Some(b"same".to_vec()));
}

#[test]
fn a_damaged_blob_or_a_row_of_another_key_is_a_miss() {
    let scratch = Scratch::new("result-damaged");
    let store = open(scratch.path());
    store.keep(&key(1), b"one".to_vec());
    store.keep(&key(2), b"two".to_vec());
    store.flush();
    let conn = raw(&store);
    // A blob whose bytes decompress to other bytes than its hash names.
    let other = zstd::bulk::compress(b"forged", 1).expect("compressed");
    conn.execute(
        "UPDATE blob SET bytes = ?1 WHERE hash = (SELECT blob FROM result WHERE key = ?2)",
        params![other, key(1).0],
    )
    .expect("the blob is changed");
    // Bytes that are no zstd frame at all.
    conn.execute(
        "UPDATE blob SET bytes = x'00ff' WHERE hash = (SELECT blob FROM result WHERE key = ?1)",
        params![key(2).0],
    )
    .expect("the blob is changed");
    assert_eq!(store.results(&[key(1), key(2)]), [None, None]);
}

#[test]
fn a_read_only_store_gives_the_results_the_local_one_lacks() {
    let shipped = Scratch::new("result-shipped");
    let local = Scratch::new("result-local");
    {
        let store = open(shipped.path());
        store.keep(&key(1), b"shipped one".to_vec());
        store.keep(&key(2), b"shipped two".to_vec());
    }
    let mut with = config(local.path());
    with.read_only = vec![shipped.path().to_path_buf()];
    let store = Store::open(&with).expect("the store opens");
    store.keep(&key(1), b"local one".to_vec());
    store.flush();
    assert_eq!(
        store.results(&[key(1), key(2)]),
        [Some(b"local one".to_vec()), Some(b"shipped two".to_vec())]
    );
    store.flush();
    let shipped_rows: i64 = raw(&store)
        .query_row("SELECT count(*) FROM result", [], |row| row.get(0))
        .expect("a count");
    assert_eq!(
        shipped_rows, 1,
        "nothing of a read-only store is written locally"
    );
}

#[test]
fn many_processes_keep_results_at_once() {
    let scratch = Scratch::new("result-threads");
    let dir = scratch.path().to_path_buf();
    drop(open(&dir));
    let threads: Vec<_> = (0..4u8)
        .map(|n| {
            let dir = dir.clone();
            thread::spawn(move || {
                let store = open(&dir);
                for m in 0..50u8 {
                    store.keep(&key(n * 50 + m), vec![n, m]);
                }
            })
        })
        .collect();
    for thread in threads {
        thread.join().expect("the thread ends");
    }
    let store = open(&dir);
    for n in 0..4u8 {
        for m in 0..50u8 {
            assert_eq!(store.result(&key(n * 50 + m)), Some(vec![n, m]));
        }
    }
}

#[test]
fn gc_removes_results_not_used_and_the_blobs_they_named() {
    let scratch = Scratch::new("result-gc");
    let store = open(scratch.path());
    store.keep(&key(1), b"old".to_vec());
    store.keep(&key(2), b"new".to_vec());
    store.flush();
    raw(&store)
        .execute(
            "UPDATE result SET used = used - ?1 WHERE key = ?2",
            params![40 * DAY, key(1).0],
        )
        .expect("the result is aged");
    let report = store.gc(30, u64::MAX, true).expect("the GC runs");
    assert_eq!((report.old, report.blobs), (1, 1));
    assert_eq!(
        store.results(&[key(1), key(2)]),
        [None, Some(b"new".to_vec())]
    );

    // A result read today is marked used, and the next GC keeps it.
    raw(&store)
        .execute("UPDATE result SET used = used - ?1", params![2 * DAY])
        .expect("the result is aged");
    assert!(store.result(&key(2)).is_some());
    store.flush();
    let report = store.gc(1, u64::MAX, true).expect("the GC runs");
    assert_eq!(report.old, 0);
    store.keep(&key(3), vec![9; 1 << 16]);
    store.flush();
    let report = store.gc(30, 1, true).expect("the GC runs");
    assert!(report.over >= 2);
    assert_eq!(store.results(&[key(2), key(3)]), [None, None]);
}
