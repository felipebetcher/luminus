//! The store of the cache of checking.
//!
//! A store is one SQLite file per compiler and schema. It holds results:
//! the bytes kept under a key ([`Store::keep`], [`Store::results`]), each
//! in a content-addressed blob compressed with zstd and checked against
//! its BLAKE3 hash on every read. It still holds the rows of bytes of the
//! cache being replaced, each of a kind ([`Table`]), and what is known of
//! the files of a worktree ([`StatRow`]). It knows bytes and hashes, never
//! terms: what a result means is for its reader.
//!
//! Every process of the machine shares the store. SQLite runs in WAL mode,
//! so a reader never waits and one writer writes at a time. A read is one
//! statement and never a long transaction, and a batch of writes is one
//! short `BEGIN IMMEDIATE` transaction. Each thread opens its own
//! connection ([`Store::reopen`]).
//!
//! The store is never needed for a run to be right. An error of SQLite is
//! a miss on a read and a dropped batch on a write, never a panic, and a
//! store that cannot be had is no store: the run checks everything.
//!
//! Work in progress is locked by key ([`Store::claim`]), so two processes
//! that run the same check do not both make it: the second waits a few
//! seconds and then finds what the first wrote. A write waits for another
//! for a second or two at most, then drops its batch: no process waits long
//! on another.

mod claim;
mod config;
mod stat;
mod store;

pub use claim::{CLAIM_WAIT, Claim, Claimed, Waiter};
pub use config::{Config, Mode};
pub use stat::{StatRow, stat_of, still};
pub use store::{
    AT_ONCE, GcReport, KEEP_DAYS, MAX_BYTES, Row, RowId, SCHEMA, Store, Table, Write, row_sum,
};
