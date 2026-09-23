//! Whether a type has a size (`lang.md` 3.3), and the `Join` that reads a
//! record in a cell as its fields in cells (2.10). A field occupies a cell
//! when it is not erased and its type has a size, so the `cells` of a `Join`
//! are checked with the same judgment.

use lus_core::ids::{JoinId, Lvl, Origin};

use crate::typing::Context;
use crate::value::Value;
use crate::{Kernel, Refusal, Why};

/// True when the type `ty`, under `depth` variables, has no size by the
/// judgment of `lang.md` 3.3. `known` are the types that facts in scope say
/// have no size. It is not built yet and refuses with `Why::NotBuilt`.
pub fn no_size(
    kernel: &mut Kernel,
    depth: Lvl,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    let _ = (depth, ty, known);
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

/// The type of the `Join` `id` in `cx`: the permission over the record in
/// the cell, once its parts check and its `cells` are exactly the fields that
/// occupy a cell (`Why::Cells` else). It is not built yet and refuses with
/// `Why::NotBuilt`.
pub fn type_of_join(kernel: &mut Kernel, cx: &Context, id: JoinId) -> Result<Value, Refusal> {
    let _ = (cx, id);
    Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;
    use crate::value::ValueKind;

    #[test]
    fn the_size_judgment_is_not_built_yet() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let ty = Value::new(ValueKind::U64(0));
        let refused = no_size(&mut kernel, Lvl(0), &ty, &[]);
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
        let refused = type_of_join(&mut kernel, &Context::new(), JoinId::new(0));
        assert_eq!(
            refused.err().map(|refusal| refusal.why),
            Some(Why::NotBuilt)
        );
    }
}
