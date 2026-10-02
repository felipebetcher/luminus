//! What a statement leaves to be bound after it (`lang.md` 2.7): the new
//! value of a local from outside a block that a write inside the block gave
//! it.

use lus_core::error::CoreError;
use lus_core::ids::{Lvl, Name, Origin, TermId};
use lus_core::term::{LetData, Term, Written};
use lus_core::value::Value;
use lus_diag::span::Loc;
use lus_syntax::intern::Symbol;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// A binding the block puts after the statement being elaborated: the new
/// value of a local.
#[derive(Clone, Debug)]
pub struct Rebind {
    /// The name the binding prints with.
    pub name: Name,
    /// The type.
    pub ty: Value,
    /// The value.
    pub value: Value,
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
    pub from: Option<(Lvl, u32)>,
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
pub fn bind_rebinds(
    ctx: &mut Ctx,
    rebinds: Vec<Rebind>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let locals = ctx.locals_len();
    let mut made = Vec::with_capacity(rebinds.len());
    for rebind in rebinds {
        let ty = ctx.quote(&rebind.ty)?;
        let value = match rebind.from {
            Some((tuple, field)) => {
                let ix = tuple
                    .to_index(ctx.depth())
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                let var = ctx.add(Term::Var(ix), origin);
                let name = ctx.no_name();
                ctx.add(Term::Proj(var, field, name), origin)
            }
            None => ctx.quote(&rebind.value)?,
        };
        ctx.push_defined(
            Some(rebind.local),
            rebind.name,
            rebind.ty.clone(),
            rebind.value.clone(),
        );
        made.push((rebind.name, ty, value));
    }
    let result = body(ctx);
    ctx.truncate_locals(locals);
    let mut term = result?;
    for (name, ty, value) in made.into_iter().rev() {
        // A local keeps the value it was written in the block, which runs
        // where the program does.
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name,
            ty,
            written: Written::None,
            twin_of: None,
            value,
            body: term,
        });
        term = ctx.add(Term::Let(id), origin);
    }
    Ok(term)
}
