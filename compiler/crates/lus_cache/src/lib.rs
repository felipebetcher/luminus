//! The store of the cache of checking.
//!
//! A store is one SQLite file per compiler and schema. It holds rows of
//! bytes under a key, in four tables ([`Table`]), pieces by the hash of
//! their bytes, and what is known of the files of a worktree
//! ([`StatRow`]). It knows bytes and hashes, never terms: what a row means
//! is for its reader.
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
//! that reach the same module do not both elaborate it: the second waits
//! and then finds what the first wrote.

mod claim;
mod config;
mod stat;
mod store;

pub use claim::{Claim, Claimed, Waiter};
pub use config::{Config, Mode};
pub use stat::{StatRow, stat_of, still};
pub use store::{AT_ONCE, GcReport, Row, RowId, SCHEMA, Store, Table, Write, piece_hash, row_sum};
