//! The integration tests of `lus_cli`, one module for each former test
//! file, linked as one binary.

#[path = "../support/mod.rs"]
mod support;

mod ahead;
mod backend;
mod check;
mod cli;
mod erased_states;
mod model;
mod modules;
mod parity;
mod snapshots;
mod syntax_fail;
