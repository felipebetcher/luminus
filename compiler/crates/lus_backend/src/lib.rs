//! The back end: the lowering from the checked core, the runtime IR with its
//! text form, layout, LLVM IR and the `clang` driver. It reads the checked
//! program through `lus_kernel` and the data of `lus_term`, and depends on no
//! other crate of the workspace.

pub mod abi;
pub mod driver;
pub mod layout;
pub mod llvm;
pub mod lower;
pub mod rir;
