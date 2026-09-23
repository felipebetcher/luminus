//! The evidence of a decided hole (`lang.md` section 3). An arithmetic goal
//! is translated into a problem of 3.1 by the kernel's own translation, and
//! its certificate is run on the negation of the goal by the kernel's own
//! checker of certificates. A `Lex` case owes what it says (2.8), and a
//! `NoSize` goal holds by the judgment of 3.3.

use lus_core::ids::{DecidedId, Origin};

use crate::{Kernel, Refusal, Why};

/// Checks the evidence of the decided hole `id` against its goal: none is
/// `Why::Unproved`, and evidence that does not prove the goal is
/// `Why::Evidence`. It is not built yet and refuses with `Why::NotBuilt`.
pub fn check_evidence(kernel: &mut Kernel, id: DecidedId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    #[test]
    fn the_evidence_check_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let refused = check_evidence(&mut kernel, DecidedId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
