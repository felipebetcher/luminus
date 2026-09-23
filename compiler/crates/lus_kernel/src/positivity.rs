//! Positivity (`lang.md` 2.4): a type former occurs in the fields of its
//! constructors only strictly positively, and each parameter the table of
//! positive parameters marks is passed only in positive positions. A
//! parameter the table does not mark is never used as if it were.

use lus_core::ids::{Origin, TypeConId};

use crate::{Kernel, Refusal, Why};

/// Checks the type former `id` and its entry in the table of positive
/// parameters, refusing with `Why::Positivity` at the field that breaks the
/// rule. It is not built yet and refuses with `Why::NotBuilt`.
pub fn check_positivity(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    #[test]
    fn the_positivity_check_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let refused = check_positivity(&mut kernel, TypeConId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
