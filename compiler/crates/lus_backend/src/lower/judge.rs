//! What the lowering asks of the checked program, and who answers. The
//! lowering judges nothing of its own: every question about a term or a type
//! of the core is the kernel's, asked of the one [`Kernel`] that reads the
//! program the kernel accepted (`docs/compiler.md` 3.6). That kernel reads the
//! store and adds nothing to it, so the lowering adds no term either.
//!
//! The values are the kernel's: a type at an instance is a [`Value`] read in a
//! [`Context`] whose `Type` binders and keys are defined as their arguments.
//! A question that the kernel refuses was answered for the generic body
//! already, so a refusal here is a defect of the compiler or a limit
//! (LUS9002), never an error of the program.

use lus_kernel::{Kernel, Refusal, Why};
use lus_term::ids::{GlobalId, Origin};
use lus_term::store::TermStore;

use super::LowerError;

pub use lus_kernel::typing::{Context, Local};
pub use lus_kernel::value::{Closure, Elim, Env, Telescope, Value, ValueKind};

/// The kernel the lowering asks, over the program it accepted.
pub type Judge<'k> = Kernel<'k, TermStore>;

/// A refusal of the kernel as an error of the lowering: a limit where the
/// kernel reached one, and a defect otherwise.
pub trait Judged<T> {
    /// The answer, or the error the lowering reports at `origin` when the
    /// kernel names no place of its own.
    fn at(self, origin: Origin) -> Result<T, LowerError>;
}

impl<T> Judged<T> for Result<T, Refusal> {
    fn at(self, origin: Origin) -> Result<T, LowerError> {
        self.map_err(|refusal| refused(origin, &refusal))
    }
}

/// The error of the lowering for a refusal of the kernel, at its place or at
/// `origin`.
pub fn refused(origin: Origin, refusal: &Refusal) -> LowerError {
    let origin = match refusal.origin.is_checker() {
        true => origin,
        false => refusal.origin,
    };
    match refusal.why {
        // A limit of the compiler, not a defect (LUS9002).
        Why::Limit => LowerError::TooDeep { origin },
        _ => LowerError::Internal {
            origin,
            what: "the kernel refused, at an instance, a term it accepted",
        },
    }
}

/// Points the kernel at one global: what it keeps for the global it reads is
/// read afresh, as the kernel's own check does for each global.
pub fn reading(judge: &mut Judge<'_>, global: GlobalId) {
    judge.global = global;
    judge.cache.clear();
}
