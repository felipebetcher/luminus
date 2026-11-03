# Contracts between the parts of the cache

`design.md` is the design. This file fixes what each part gives the others,
so the parts can be written apart and joined. Names and signatures here are
binding: a part that needs another shape says so in its report, and does
not change the other part.

## What is already in the tree

- `lus_image::hash::{Hash, Hasher, hash_bytes}`: BLAKE3 at 256 bits, a
  context per kind (`Hasher::new("luminus cache 1 <kind>")`), numbers in
  little-endian, `usize` as `u64`. `Hasher` is also a `std::hash::Hasher`.
- `lus_core::signature::GlobalDecl`: `body` is private. `body()` notes a
  read of the body (`read_set::Read::Body`), `has_body()`, `lacks_body()`
  and `presence()` note only `HasBody`, `body_unnoted()` notes nothing and
  is for what copies, writes or prints. `GlobalDecl::new(name, ty, body,
  unfold, kind)`, `with_body`, `id()`.
- `lus_core::read_set`: runs nest. `start()` opens a run inside the open
  one, `finish()` closes the innermost and also notes its reads in the run
  around it, `note_all(&[Read])` notes reads taken from a record, `clear()`
  and `depth()`. Each thread has its own runs.
- `lus_core::ids::Relocate`: a map of ids from one numbering to another,
  one method per kind of id, `None` where an id does not move.
- `lus_core::store::portable::Piece::shape(name_text) -> Hash`: the hash
  of a piece's ops and of the kinds of what it names outside (names by
  their text), without places.
- `lus_elab::verdicts::{Offer, Found, offers, keep}`: the elaborator's side
  of the verdicts of the kernel. Stubs now: `offers` gives nothing and
  `keep` keeps nothing.
- `lus_elab::cache::{TakenDecision, decision_candidates, keep_decision}`:
  the store's side of decided holes. Stubs now.

## The rules every part follows

- Write in English, in plain short sentences, as the code around does:
  doc comments on every item, a `# Cost` section where the crate has them,
  no mention of plans, agents, rounds or `docs/scratchpad` in code,
  comments, tests or commit messages (`CLAUDE.md`).
- Do not build, test, run `cargo` or anything heavy: the machine is shared
  and small. Read code, write code. Another session compiles and fixes.
- Edit only the files your part names. Where you must touch another file,
  keep the change small and list it in your report.
- Commit on your branch with Conventional Commits, and say in the report
  what you did not finish, what you are unsure of, and every place a
  reader should check first.

## Part S: the store (`lus_cache`)

A new crate `compiler/crates/lus_cache`. It knows bytes and hashes, never
terms. It depends on `lus_image` (for `Hash`) and `rusqlite` with the
feature `bundled`. Add `rusqlite = { version = "0.37", features =
["bundled"] }` (or the newest 0.3x) to `[workspace.dependencies]`. Update
`docs/compiler.md`: the row "Crates from outside" in section 1 (add
`blake3` and `rusqlite` with SQLite bundled, and why: the store of the cache
of checking, `docs/scratchpad/cache/design.md` is not cited; say why in
terms of the compiler), and a row for `lus_cache` in the table of crates of
section 2.

```rust
pub enum Mode { Off, On, Verify }
pub struct Config {
    pub mode: Mode,
    pub dir: PathBuf,
    pub identity: Hash,
    pub read_only: Vec<PathBuf>,
    pub say: bool,
}
impl Config {
    /// From the environment, for a compiler of `identity`:
    /// `LUS_CACHE` = `off` | `on` (the default once the cache is
    /// trusted; `off` until then is the caller's choice) | `verify`;
    /// `LUS_CACHE_DIR`, else the user's cache directory
    /// (`$XDG_CACHE_HOME/luminus` or `~/.cache/luminus` on Linux,
    /// `~/Library/Caches/luminus` on macOS); `LUS_CACHE_FROM`, read-only
    /// stores separated by the platform's path separator; `LUS_CACHE_SAY`.
    pub fn from_env(identity: Hash, default: Mode) -> Config;
}

pub enum Table { Statement, Module, Verdict, Hole }

pub struct RowId(/* private */);
pub struct Row { pub id: RowId, pub bytes: Vec<u8> }

pub struct Store { /* a connection; Send, not Sync */ }
impl Store {
    /// Opens or makes the store of this identity; `None` when it cannot be
    /// had (off, a read-only or network file system, an error), and then
    /// says why once when `say`.
    pub fn open(config: &Config) -> Option<Store>;
    /// Another connection to the same files, for another thread.
    pub fn reopen(&self) -> Option<Store>;
    /// The rows of `table` under `key`, oldest first, local store first and
    /// then each read-only store in order.
    pub fn rows(&self, table: Table, key: &Hash) -> Vec<Row>;
    /// The bytes of a piece, checked against their hash.
    pub fn piece(&self, hash: &Hash) -> Option<Vec<u8>>;
    pub fn has_piece(&self, hash: &Hash) -> bool;
    /// What the store knows of a file of a worktree, by its absolute path.
    pub fn stat(&self, path: &str) -> Option<StatRow>;
    /// A batch of writes, committed at once.
    pub fn write(&self) -> Write<'_>;
    /// Marks rows used now. Flushed when the store is dropped or `flush`
    /// is called, and only for rows not marked in the last day.
    pub fn used(&self, rows: &[RowId]);
    pub fn flush(&self);
    /// The lock of work in progress on `key` (see below).
    pub fn claim(&self, key: &Hash) -> Claimed;
    /// Removes what was not used for `days`, then the oldest rows past
    /// `max_bytes`, then the pieces no row uses. At most once a day unless
    /// `force`, and only by a process that finds the GC lock free.
    pub fn gc(&self, days: u32, max_bytes: u64, force: bool) -> Option<GcReport>;
}

pub struct Write<'s> { /* ... */ }
impl Write<'_> {
    /// A row under `key`, with the pieces it uses. A row with the same
    /// bytes under the same key is not written twice.
    pub fn row(&mut self, table: Table, key: &Hash, bytes: &[u8], pieces: &[Hash]);
    pub fn piece(&mut self, hash: &Hash, bytes: &[u8]);
    pub fn stat(&mut self, row: &StatRow);
    /// One `BEGIN IMMEDIATE` transaction. False when it could not be
    /// written; never a panic.
    pub fn commit(self) -> bool;
}

pub struct StatRow {
    pub path: String,
    pub dev: u64, pub ino: u64, pub size: u64,
    pub mtime_ns: i64, pub ctime_ns: i64,
    pub hash: Hash,
    pub written_ns: i64,
}
/// The metadata of a file, as `StatRow` keeps it, with its hash unset.
pub fn stat_of(path: &Path) -> Option<StatRow>;
/// Whether a row still stands for the file as `now` reads it: the same
/// device, inode, size, mtime and ctime, and an mtime older than the row by
/// more than the granularity of the clock (git's rule for racy files).
pub fn still(row: &StatRow, now: &StatRow) -> bool;

pub enum Claimed { Mine(Claim), Busy(Waiter) }
pub struct Claim { /* holds the lock until dropped */ }
pub struct Waiter { /* ... */ }
impl Waiter {
    /// Waits until the holder lets go, or `limit` passes. True when it let
    /// go. Polls `try_lock` with a growing pause, from 5 ms to 100 ms.
    pub fn wait(self, limit: Duration) -> bool;
}
```

Inside:

- The file is `<dir>/<first 16 hex digits of identity>-<schema>.db`, the
  directory made with mode 0700. `meta(name, value)` holds the schema, the
  identity, when it was made, when GC last ran.
- Each table of `Table`: `(id INTEGER PRIMARY KEY, key BLOB, sum BLOB,
  bytes BLOB, used INTEGER)` with an index on `key` and a unique index on
  `(key, sum)`, `sum` the BLAKE3 of `bytes`. `piece(hash BLOB PRIMARY KEY,
  bytes BLOB) WITHOUT ROWID`, `uses(row_table, row_id, piece)` for GC,
  `stat(path PRIMARY KEY, ...) WITHOUT ROWID`.
- Pragmas: `journal_mode=WAL`, `synchronous=NORMAL`, `busy_timeout=30000`,
  `journal_size_limit=67108864`, `mmap_size=268435456`.
- Reads are single statements, never a long transaction. After a commit,
  a passive checkpoint when the WAL passed 64 MiB.
- A read-only store is attached with `mode=ro&immutable=1`.
- An error of SQLite is a miss on read and a dropped batch on write; a file
  that reports `SQLITE_CORRUPT` or `SQLITE_NOTADB` is renamed
  `<file>.broken-<ns>` and a new one made.
- A network file system on Linux (the mount of the directory in
  `/proc/self/mounts` is `nfs`, `nfs4`, `cifs`, `smb3`, `fuse.sshfs`, ...):
  the store is not opened.
- Locks: 1024 empty files `<dir>/locks/<n>`, `n` the first two bytes of
  the key modulo 1024, never deleted; `std::fs::File::try_lock` (stable
  since Rust 1.89).
- Tests in the crate: rows round trip, several rows per key, a row written
  twice, pieces checked, a read-only store attached, two threads with their
  own connection writing at once, a claim held and waited for, a broken
  file replaced, GC by age and by size.

## Part K: verdicts of the kernel (`lus_kernel`, `lus_cli/src/pipeline.rs`)

Goal: the kernel takes, in place of checking a global again, a verdict an
earlier run kept, and says, for each global it checks and accepts, what it
read and what its check left for the globals after it and for the end of
the check.

- Read `lus_kernel/src/lib.rs` (`Checking`, `Kept`, `check_program`),
  `lus_cli/src/pipeline.rs` and `lus_elab/src/verdicts.rs`.
- What checking a global leaves in `Kept` that a later global or
  `Checking::finish` reads is its share. Write it as a type `Left` of
  `lus_kernel`, with `lus_image::Image`, and with a way to move every id
  it holds through `&mut dyn lus_core::ids::Relocate` (`fn relocate(&self,
  map) -> Option<Left>`). A share that holds what cannot be written so (a
  value, a closure) is either made again from the terms when the global is
  taken, or makes the global not keepable: say which in the report.
- What only speeds the kernel up (`cache`, `global_values`,
  `declared_types`, the class tables, ...) is not part of `Left`.
- A cycle of definitions is checked as one: its members are taken
  together or checked together.
- The reads: around the check of each global (or cycle), on the kernel's
  thread, `read_set::start()` and `read_set::finish()`. The signature's
  accessors note the reads; `GlobalDecl::body()` notes a body. Reads of
  `CheckInfo` for another global are noted by the kernel as
  `Read::Derived("info", id)`. A read of what `Kept` holds of another
  global (its kind, its calls, its refinements, whether it was typed) is a
  dependency: the verdict holds only while that global was itself taken in
  this run. Keep those globals in the payload with the `Left`.
- The payload is the kernel's own bytes: the `Left` and the globals it
  depends on, written with ids moved through the map `Found::payload` is
  given. `Offer::payload` is read back and moved into the run with
  `Offer::relocate`.
- API, at least:

  ```rust
  /// A verdict an earlier run kept, offered for globals of this run.
  pub struct Offered {
      pub globals: Vec<GlobalId>,
      pub payload: Vec<u8>,
      pub relocate: Box<dyn Relocate + Send>,
  }
  /// A global (or cycle) checked and accepted in this run, to keep.
  pub struct Accepted {
      pub globals: Vec<GlobalId>,
      pub reads: Vec<lus_core::read_set::Read>,
      pub payload: Box<dyn FnOnce(&mut dyn Relocate) -> Option<Vec<u8>> + Send>,
  }
  impl Checking {
      /// As `module`, taking each offered verdict whose dependencies were
      /// all taken in this run, and checking the rest.
      pub fn module_offered<S: Terms>(&mut self, store: &S, signature: &Signature,
          info: &CheckInfo, globals: &[GlobalId], some_value: &dyn Fn(Name) -> bool,
          mains: &[GlobalId], offered: Vec<Offered>);
      /// What was checked and accepted since the last call.
      pub fn accepted(&mut self) -> Vec<Accepted>;
  }
  /// As `check_program`, with offers, and what was accepted.
  pub fn check_program_offered<S: Terms>(store: &S, signature: &Signature,
      info: &CheckInfo, globals: &[GlobalId], some_value: &dyn Fn(Name) -> bool,
      mains: &[GlobalId], offered: Vec<Offered>)
      -> (Result<(), Vec<Refusal>>, Vec<Accepted>);
  ```

  `lus_kernel` does not depend on `lus_elab`: `lus_cli` turns
  `lus_elab::verdicts::Offer` into `Offered`, and `Accepted` into
  `lus_elab::verdicts::Found`, field for field.
- `pipeline.rs`: before a module is sent to the thread, ask
  `lus_elab::verdicts::offers(run, globals)` and send the offers with it.
  When the thread's answer counts, keep what it checked with
  `lus_elab::verdicts::keep(run, found)`. When the kernel runs at the end
  on the whole run instead, offer and keep the same way. A refusal is never
  kept.
- `Checking::finish` runs every time, over `Kept` as checked and taken
  globals left it.

## Part H: decided holes by their problem (`lus_elab`)

Goal: a hole whose problem an earlier run decided is not decided again,
in the same statement, another statement or another program.

- Read `lus_elab/src/ctx.rs` (`decide_hole_*`, `decide_in_place`,
  `decide_holes`), `lus_elab/src/holes.rs`, `lus_core::store::portable`,
  and `docs/lang.md` section 3.
- Find the point where one hole is decided from its problem: the goal, the
  hypotheses in scope, the options of the decision. The decision is a
  function of that problem and of what the decider reads of the signature
  (the definitions it unfolds, the lemmas it asks): make that true where it
  is not, and say where in the report.
- The key: export the problem's terms with `Export` into a `Piece` and
  hash it with `Piece::shape`, with the options of the decision added (a
  second `Hasher` over the shape and the options). The outside list of that
  piece is what the decision is over in this run.
- Ask `crate::cache::decision_candidates(ctx, &key, &piece.outside)`. Each
  candidate holds the piece of what the decision made, with the run's id
  for each thing it names outside, and the reads to note: import it into
  the store (`TermStore::import`), make the hole decided as the decider
  would, and `read_set::note_all(&reads)`. When there is none, decide
  inside `read_set::start()` and `finish()`, export what the decision made
  (the decided hole, its evidence and certificate, every term they reach)
  into a piece, and give it with the reads to
  `crate::cache::keep_decision`.
- A decision that failed, or reported anything, is not kept.
- Write the decision side in a new file `lus_elab/src/decisions.rs`, and
  keep the hooks in `ctx.rs` and `holes.rs` small.

## Part L: terms read when asked (`lus_core`)

Goal: a global, a type former or a constructor of the run may stand in the
signature before its terms are in the store, and its terms come in the
first time something reads them, without the reader asking for it and
without `&mut` on the store.

- Read `lus_core/src/store.rs` (`TermStore`, marks, rewinds, `Terms`),
  `lus_core/src/signature.rs`, `lus_core/src/store/portable.rs`
  (`TermStore::import`), and how `lus_core::eval::Cx` holds both.
- A base layer of the store: nodes and side lists added through a shared
  reference, with ids of their own that no rewind, mark, overwrite or
  compaction reaches, readable as any node is through `TermStore` and
  `Terms`. The layer is shared by every clone of the store and by the copy
  the kernel's thread holds (`StoreCopy`), so it is `Send` and `Sync`
  behind `Arc`. Prefer a vetted crate for an append-only vector with stable
  addresses to `unsafe` of our own (`docs/compiler.md`); if `unsafe` it
  must be, keep it in one module with `// SAFETY:` comments, as the
  workspace lints ask.
- `TermStore::import_shared(&self, piece, outside) -> Result<Imported,
  CoreError>`: an import into the layer, as `import` does into the store.
- In the signature, a global whose declaration is stored: its name, kind
  and flags at once, and its type and body from a loader the first time
  `Signature::global` or another accessor reads it. The same for a type
  former and for a constructor. The loader is a `Box<dyn Fn(&TermStore) ->
  Result<..>>` given when the entry is added; the signature reaches the
  store's layer through what `Cx` gives it.
- `*_if_loaded` accessors for what walks every global and must not bring
  them all in (the copies of `pipeline.rs`, `roots_of_all`, printing).
- List in the report every place in the other crates that walks every
  global or type former and so would bring every term in, and what each
  needs.
- Tests in `lus_core`: a stored global read through each accessor; a rewind
  below the moment it came in leaves it in; a clone and a copy read it.
