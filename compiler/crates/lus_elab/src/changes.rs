//! What a statement leaves to be bound after it (`lang.md` 2.7): the new
//! value of a local from outside a block that a write inside the block gave
//! it.

use lus_core::error::CoreError;
use lus_core::ids::{LocalId, Name, Origin, TermId};
use lus_core::term::{Term, Written};
use lus_core::value::Value;
use lus_diag::span::Loc;
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, LetBound};
use crate::error::{Elab, ElabError};

/// A binding the block puts after the statement being elaborated: the new
/// value of a local.
#[derive(Clone, Debug)]
pub struct Rebind<'r> {
    /// The name the binding prints with.
    pub name: Name,
    /// The type.
    pub ty: Value<'r>,
    /// The value.
    pub value: Value<'r>,
    /// Set when a branch of a `match` made the change: only that branch
    /// took it, so it is not the value of the local after the `match`.
    pub branch: Option<Branched>,
    /// The name of the local from outside a block that a write inside the
    /// block gave this new value: it is bound again after the statement
    /// that holds the block (`lang.md` 2.7).
    pub local: Symbol,
    /// The hidden tuple a block left and the field of it that holds the
    /// value at run time, so that it is read there, not computed again
    /// (`lang.md` 2.7).
    pub from: Option<(LocalId, u32)>,
}

/// Where a branch changed a local that outlives the `match`: the block
/// after the `match` may not read that local until its value after the
/// `match` is built (`lang.md` 2.7).
#[derive(Clone, Copy, Debug)]
pub struct Branched {
    /// The branch.
    pub at: Loc,
    /// What the refusal of a read after it says is not built.
    pub why: &'static str,
}

/// What a read after a change in a branch says is not built.
pub const IN_A_BRANCH: &str = "a change in a branch that reaches the block";

/// Binds the rebinds of a statement, in order, around what `body` makes
/// under them: each one a `Let`.
pub fn bind_rebinds<'r>(
    ctx: &mut Ctx<'_, 'r>,
    rebinds: Vec<Rebind<'r>>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let locals = ctx.mark();
    let mut made = Vec::with_capacity(rebinds.len());
    for rebind in rebinds {
        let ty = ctx.quote(&rebind.ty)?;
        let value = match rebind.from {
            Some((tuple, field)) => {
                if ctx.place_of(tuple).is_none() {
                    return Err(ElabError::Core(CoreError::BadId));
                }
                let var = ctx.add(Term::Free(tuple), origin);
                let name = ctx.no_name();
                ctx.add(Term::Proj(var, field, name), origin)
            }
            None => ctx.quote(&rebind.value)?,
        };
        let local = ctx.push_defined(Some(rebind.local), rebind.name, rebind.ty, rebind.value);
        // A local keeps the value it was written in the block, which runs
        // where the program does.
        made.push(LetBound {
            name: rebind.name,
            ty,
            written: Written::None,
            value,
            local,
        });
    }
    let result = body(ctx);
    ctx.truncate(locals);
    ctx.bind_lets(made, result?, origin)
}
