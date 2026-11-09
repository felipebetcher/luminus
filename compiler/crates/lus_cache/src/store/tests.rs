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

/// A connection of its own to the local file, to change what the store
/// cannot be asked to.
fn raw(store: &Store) -> Connection {
    let conn = Connection::open(&store.file).expect("the file opens");
    conn.busy_timeout(Duration::from_secs(30))
        .expect("a busy timeout");
    conn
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
    store.keep(&key(1), b"new".to_vec());
    store.flush();
    assert_eq!(store.result(&key(1)), Some(b"new".to_vec()));
    let aside = fs::read_dir(scratch.path())
        .expect("the directory is read")
        .flatten()
        .filter(|entry| entry.file_name().to_string_lossy().contains(".broken-"))
        .count();
    assert_eq!(aside, 1);
}

#[test]
fn a_write_while_another_holds_the_lock_is_dropped_soon() {
    let scratch = Scratch::new("busy");
    let store = open(scratch.path());
    let conn = raw(&store);
    conn.execute_batch("BEGIN IMMEDIATE")
        .expect("the lock of the writer is taken");
    let start = std::time::Instant::now();
    store.keep(&key(1), b"late".to_vec());
    store.flush();
    assert!(start.elapsed() < BUSY + Duration::from_secs(2));
    conn.execute_batch("ROLLBACK").expect("the lock is let go");
    assert_eq!(store.result(&key(1)), None);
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
