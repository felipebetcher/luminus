//! The back end: the lowering from the checked core, the runtime IR with its
//! text form, layout, LLVM IR and the `clang` driver. It depends on `lus_core`
//! and on no other crate of the workspace.

#![forbid(unsafe_code)]

pub mod abi;
pub mod driver;
pub mod layout;
pub mod llvm;
pub mod lower;
pub mod rir;
