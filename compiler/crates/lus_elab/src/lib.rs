//! Modules and top-level names: the run finds every module a program needs,
//! orders them, and reports the errors of phase 1.
//!
//! [`graph::load`] reads the files and builds the [`session::Session`]: every
//! module in the order of `lang.md` section 10, with its tree, what it imports
//! and whether it will be checked. The bodies of definitions are not looked at
//! here.

#![forbid(unsafe_code)]

pub mod closest;
pub mod files;
pub mod graph;
pub mod items;
pub mod lookup;
pub mod session;
pub mod unify;

pub use files::{DiskFiles, Files, ReadError};
pub use graph::load;
pub use items::collect;
pub use session::{Because, Import, Module, ModuleId, ModuleState, Session};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_items;
