//! Evaluation: a term under an environment becomes a value, and a value
//! becomes its weak head normal form. Evaluation is structural; a call of a
//! transparent global or `Fix` unfolds, a `match` on a constructor or a `Nat`
//! literal takes its branch, and everything else is stuck.

use lus_core::ids::{Origin, TermId};

use crate::value::{Env, Value};
use crate::{Kernel, Refusal, Why};

/// What `whnf` has computed, by term and environment identity. It lives for
/// the check of one global and is the only cache of the kernel: a cache of
/// conversion could close a relation that is not transitive.
#[derive(Debug, Default)]
pub struct Cache {}

impl Cache {
    /// A cache that holds nothing.
    pub fn new() -> Self {
        Cache::default()
    }

    /// Forgets everything, when the check of a global ends.
    pub fn clear(&mut self) {}
}

/// Evaluates `term` under `env`. A `match` with no branch for its scrutinee
/// refuses with `Why::NoBranch`, and a term past the limits with
/// `Why::Limit`. It is not built yet and refuses with `Why::NotBuilt`.
pub fn eval(kernel: &mut Kernel, env: &Env, term: TermId) -> Result<Value, Refusal> {
    let _ = env;
    Err(kernel.refuse_at(term, Why::NotBuilt))
}

/// The weak head normal form of `value`: its head unfolded and its waiting
/// eliminations run as far as the rules of evaluation go. It is not built
/// yet and refuses with `Why::NotBuilt`.
pub fn whnf(kernel: &mut Kernel, value: &Value) -> Result<Value, Refusal> {
    let _ = value;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::term::Term;

    use crate::testing::Program;
    use crate::value::ValueKind;

    #[test]
    fn evaluation_is_not_built_yet() {
        let mut program = Program::new();
        let term = program.store.add(Term::U64(3), Origin(2));
        let mut kernel = program.kernel();
        let refused = eval(&mut kernel, &Env::new(), term).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::NotBuilt));
        // The refusal stands where the term was written.
        assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(2)));
        let value = Value::new(ValueKind::U64(3));
        let refused = whnf(&mut kernel, &value);
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
