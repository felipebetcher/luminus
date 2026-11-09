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
//!
//! # The doc of a routine
//!
//! Every `fn` and `struct` of `lus_core`, `lus_kernel` and this crate that
//! is seen outside its module, `public` or `public(crate)`, has a `///`. After its
//! first paragraph come these sections, each a heading, in this order:
//!
//! - `# Cost`: what it walks and how many times, in terms of its inputs:
//!   "walks the term once", "linear in the length of the index", "calls
//!   `force` per binder". A routine that walks a whole term on every call
//!   says so plainly, and says how often its callers call it.
//! - `# Invariants`: what it assumes of its inputs and of the store, and
//!   what it must not do: "never clones the index; shares the node".
//! - `# Mirrors`: in the kernel, the item of the core or of this crate that
//!   decides the same rule, with its section of `lang.md`; there, the item
//!   of the kernel back. A disagreement between the two checkers then has
//!   two places that point at each other.
//! - `# Called by`: the main callers.
//!
//! A section with nothing to say is left out; a pure accessor has none.
//! Every name in a section is an intra-doc link, ``[`Ctx`]`` or
//! ``[`crate::holes::reported`]``, so that a rename breaks the build. Rustdoc
//! cannot link into a crate this one does not depend on (the core and this
//! crate do not depend on the kernel, nor the kernel on this crate), nor to
//! an item private to another module. There the name is its full path in a
//! code span, `lus_kernel::eval::whnf` or `crate::holes::reported`, with
//! the type before a method, and the test `sections` of `lus_testkit` checks
//! that the item is there and that the `# Mirrors` of an item of another
//! crate names this one back.
//!
//! The rule holds for `pub(crate)` as for `pub`. Inside a crate the two
//! differ only in whether another crate may call the routine; what a pass
//! costs and which rule it shares with the kernel do not depend on that. A
//! private `fn` is read where it is called, and is left to its module.

pub mod address;
pub mod alias;
pub mod block;
pub mod bundled;
mod cache;
/// The cache a run takes from and keeps what it checked in, and the
/// identity of the compiler it is kept for.
pub mod kept {
    pub use crate::cache::{Cache, SameVerdicts, identity};
}
pub mod call;
pub mod cases;
pub mod changes;
pub mod checker_call;
pub mod closest;
pub mod constant;
pub mod content;
pub mod ctx;
pub mod cycle_order;
pub mod decide;
pub mod devices;
pub mod dump;
pub mod edits;
pub mod equal_types;
pub mod error;
pub mod expr;
mod extremes;
pub mod facts;
pub mod files;
pub mod fix;
pub mod function;
pub mod generalize;
pub mod graph;
pub mod hoist;
pub mod holes;
pub mod hypotheses;
pub mod indices;
pub mod inductive;
pub mod items;
pub mod kernel;
pub mod lambda;
mod literal;
pub mod lookup;
pub mod loops;
pub mod machine;
pub mod matching;
pub mod measure;
pub mod measure_search;
pub mod meets;
pub mod memory;
pub mod moves;
pub mod names;
pub mod numbers;
pub mod opened;
pub mod operator;
pub mod passes;
pub mod path;
pub mod pattern;
pub mod print;
pub mod pub_signature;
mod quotient;
pub mod reads;
mod rewrite;
pub mod roles;
mod root_paths;
pub mod session;
pub mod some;
pub mod statics;
pub mod table;
pub mod tokens;
pub mod top;
pub mod trace;
pub mod tuple;
pub mod unify;
mod vector;
pub mod verdicts;

pub use ctx::{Ctx, ErasedAs, Local, LocalKind, Opened, OpenedField, Position, SelfFunction};
pub use error::{Elab, ElabError, NotCheckedBecause};
pub use expr::{check, infer};
pub use files::{DiskFiles, Files, Overlay, ReadError, target_module};
pub use graph::{RootClash, load, root_clash};
pub use holes::{Asked, Decide, FoundHole, ReportedHole};
pub use items::collect;
pub use session::{Because, Bound, Import, Module, ModuleId, ModuleState, Session};
pub use top::{Elaboration, NotChecked, elaborate};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_items;
