//! `match` (`lang.md` 2.6): which constructors fit the scrutinee's indices,
//! found by a first-order unification of their result indices, and the check
//! of each branch under the definitions that unification learned. A
//! constructor that does not fit has no branch, and every other one has one.

use lus_core::ids::{CtorId, Lvl, MatchId, Origin};

use crate::typing::Context;
use crate::value::Value;
use crate::{Kernel, Refusal, Why};

/// Whether a constructor fits the indices of a scrutinee's type.
#[derive(Clone, Debug)]
pub enum Fit {
    /// It fits. Each pair is a local of the context, by level, that the
    /// unification bound, and what it was bound to. A branch defines them for
    /// its extent.
    Fits(Vec<(Lvl, Value)>),
    /// It does not fit: a constructor against another, a literal against a
    /// constructor it is not, or a variable against a term that holds it.
    NoFit,
}

/// Whether the constructor `ctor` fits a scrutinee of type `ty`, in `cx`.
/// `ty` is in weak head normal form: the type former applied to its
/// parameters and indices. It is not built yet and refuses with
/// `Why::NotBuilt`.
pub fn fits(kernel: &mut Kernel, cx: &Context, ty: &Value, ctor: CtorId) -> Result<Fit, Refusal> {
    let _ = (cx, ty, ctor);
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

/// The type of the `match` `id` in `cx`: the motive at the scrutinee, once
/// the branches are exactly the constructors that fit (`Why::Coverage` else)
/// and each one checks. It is not built yet and refuses with
/// `Why::NotBuilt`.
pub fn type_of_match(kernel: &mut Kernel, cx: &Context, id: MatchId) -> Result<Value, Refusal> {
    let _ = (cx, id);
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;
    use crate::value::ValueKind;

    #[test]
    fn matching_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let cx = Context::new();
        let ty = Value::new(ValueKind::U64(0));
        let refused = fits(&mut kernel, &cx, &ty, CtorId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
        let refused = type_of_match(&mut kernel, &cx, MatchId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
