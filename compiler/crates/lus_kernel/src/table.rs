//! The declared types whose layout the backend's table gives (`lang.md`
//! 1.3, 2.2, section 5). A declared `* Type` or `1 Type` is one of them, or
//! the declaration is refused: a value of it would be in the program with
//! bytes nobody knows. A `tracked Type` and a `0 Type` have no bytes.
//!
//! The readings of layouts and of `Filled` rely on this: a declared type
//! holds no array that they do not see, since each one in the program is a
//! type of the table, and they know every one.

use lus_core::ids::{GlobalId, Lvl, Origin};
use lus_core::signature::{GlobalKind, Signature};
use lus_core::term::SortClass;

use crate::eval::{binders, eval, fresh, open, whnf};
use crate::value::{Env, ValueKind};
use crate::{Kernel, Refusal, Why};

/// The declared types of the table, as `lang.md` section 5 lists them:
/// `Integer`, `Byte`, `Ref`, `Array`, `Thread`, `Str`, and `Unaligned`,
/// which is `T` at alignment 1. The table also holds `u64` under its own
/// name, the one word: the library defines it as an `Integer`, and where
/// it is declared instead it is that word.
pub fn table(signature: &Signature) -> [Option<GlobalId>; 8] {
    let builtins = signature.builtins();
    [
        builtins.u64_type,
        builtins.integer,
        builtins.byte,
        builtins.ref_type,
        builtins.array,
        builtins.thread,
        builtins.str_type,
        builtins.unaligned,
    ]
}

/// True when the declared type or former `id` is in the table.
pub fn in_table(signature: &Signature, id: GlobalId) -> bool {
    table(signature).contains(&Some(id))
}

/// How many binders deep the type of a declared former is read.
const DEPTH: usize = 256;

/// Refuses the global `id` when it is a declared type or former of class
/// `*` or `1` that is not in the table (LUS6009). The class is the sort its
/// type gives, under every binder of a former.
pub fn check_table(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if decl.kind != GlobalKind::Extern || in_table(kernel.signature, id) {
        return Ok(());
    }
    let ty = decl.ty;
    let written = eval(kernel, &Env::new(), ty)?;
    let mut at = whnf(kernel, &written)?;
    let mut depth = 0usize;
    for _ in 0..DEPTH {
        match at.kind() {
            ValueKind::Pi(telescope, closure, _) => {
                let count = binders(kernel, telescope, Origin::CHECKER)?.len();
                let level = Lvl(u32::try_from(depth).unwrap_or(u32::MAX));
                let vars = fresh(level, count);
                depth = depth.saturating_add(count);
                let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                at = whnf(kernel, &result)?;
            }
            ValueKind::Sort(_, SortClass::Many | SortClass::One) => {
                return Err(kernel.refuse_at(ty, Why::Table));
            }
            _ => return Ok(()),
        }
    }
    Err(kernel.refuse_at(ty, Why::Limit))
}
