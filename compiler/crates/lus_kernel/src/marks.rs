//! Marks and the erased fragment (`lang.md` 1.1 to 1.3, 2.10). The uses of
//! each binder are counted along every path and checked against the marks the
//! core gives: a `1` binder is used exactly once, a `0` binder never at
//! runtime, a `*` binder any number of times. Nothing is inferred, and a mark
//! larger than it needs to be passes.

use lus_core::ids::{GlobalId, Origin};

use crate::{Kernel, Refusal, Why};

/// Checks the marks of every binder of the global `id` against its uses
/// (`Why::Marks`), and its entry in the table of erased definitions
/// (`Why::ErasedUse`, `Why::ErasedMatch`, `Why::Erased`). It is not built yet
/// and refuses with `Why::NotBuilt`.
pub fn check_marks(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let _ = id;
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    #[test]
    fn the_marks_check_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let refused = check_marks(&mut kernel, GlobalId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
