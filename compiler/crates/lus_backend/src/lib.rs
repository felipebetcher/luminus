//! The back end (m5.md part B): the runtime IR with its text form, layout,
//! LLVM IR and the `clang` driver. It depends on no other crate of the
//! workspace.

#![forbid(unsafe_code)]

pub mod abi;
pub mod driver;
pub mod layout;
pub mod llvm;
pub mod rir;
