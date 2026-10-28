//! Modules and top-level names: the run finds every module a program needs,
//! orders them, and reports the errors of phase 1.
//!
//! [`graph::load`] reads the files and builds the [`session::Session`]: every
//! module in the order of `lang.md` section 8, with its tree, the modules it
//! reaches and whether it will be checked. The bodies of definitions are not
//! looked at here.
//!
//! [`top::elaborate`] is phase 2: it walks those modules and turns every item
//! into a core term, with every implicit argument and every conversion
//! decided.

pub mod address;
pub mod block;
pub mod bundled;
pub mod call;
pub mod cases;
pub mod changes;
pub mod checker_call;
pub mod closest;
pub mod constant;
pub mod content;
pub mod ctx;
pub mod devices;
pub mod dump;
pub mod equal_types;
pub mod error;
pub mod expr;
pub mod facts;
pub mod files;
pub mod fix;
pub mod function;
pub mod graph;
pub mod hoist;
pub mod holes;
pub mod hypotheses;
pub mod indices;
pub mod inductive;
pub mod items;
pub mod lambda;
mod literal;
pub mod lookup;
pub mod loops;
pub mod matching;
pub mod measure;
pub mod measure_search;
pub mod meets;
pub mod memory;
pub mod moves;
pub mod names;
pub mod opened;
pub mod operator;
pub mod passes;
pub mod path;
pub mod pattern;
pub mod print;
pub mod pub_signature;
pub mod reads;
pub mod roles;
mod root_paths;
pub mod session;
pub mod some;
pub mod statics;
pub mod tokens;
pub mod top;
pub mod trace;
pub mod tuple;
pub mod unify;

pub use ctx::{Ctx, ErasedAs, Local, LocalKind, Opened, OpenedField, Position, SelfFunction};
pub use error::{Elab, ElabError, NotCheckedBecause};
pub use expr::{check, infer};
pub use files::{DiskFiles, Files, Overlay, ReadError};
pub use graph::{RootClash, load, root_clash};
pub use holes::{Asked, Decide, FoundHole, ReportedHole};
pub use items::collect;
pub use session::{Because, Bound, Import, Module, ModuleId, ModuleState, Session};
pub use top::{Elaboration, NotChecked, elaborate};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_items;
