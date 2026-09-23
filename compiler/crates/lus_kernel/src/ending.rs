//! Recursion and ending (`lang.md` 2.8, 2.14). A recursive call passes a
//! piece of a parameter, a loop calls its name in tail position only, and a
//! `decreases` loop proves its measure goes down at each call. The table of
//! what may not end is closed under 2.8: an entry is true exactly when its
//! definition holds an `unbounded` loop, mentions a true entry or calls a
//! function value, and an erased definition's entry is never true.

use lus_core::ids::{GlobalId, Origin};

use crate::{Kernel, Refusal, Why};

/// Checks the recursion of the global `id` (`Why::Recursion`) and its entry
/// in the table of what may not end (`Why::Ending`). It is not built yet and
/// refuses with `Why::NotBuilt`.
pub fn check_ending(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    #[test]
    fn the_ending_check_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let refused = check_ending(&mut kernel, GlobalId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
