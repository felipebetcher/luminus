//! Conversion: whether two values are equal by the rules of the core. It
//! compares weak head normal forms, with eta for functions and tuples, and
//! unfolds when the heads differ. It keeps no cache.

use lus_core::ids::{Lvl, Origin};

use crate::value::Value;
use crate::{Kernel, Refusal, Why};

/// True when `left` and `right`, under `depth` variables, are convertible.
/// It refuses only when a limit is reached (`Why::Limit`). It is not built
/// yet and refuses with `Why::NotBuilt`.
pub fn conv(kernel: &mut Kernel, depth: Lvl, left: &Value, right: &Value) -> Result<bool, Refusal> {
    let _ = (depth, left, right);
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;
    use crate::value::ValueKind;

    #[test]
    fn conversion_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let one = Value::new(ValueKind::U64(1));
        let refused = conv(&mut kernel, Lvl(0), &one, &one);
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
