//! Rebinding by path and the opened record (m2c.md C5, `lang.md` 2.10).
//! M2.14 builds it.
//!
//! M2.11 only moves the refusals out of `block.rs`, `matching.rs` and
//! `pattern.rs`, so that the package that builds this edits this file and no
//! other. The two that bind give the same LUS9001 those places gave before,
//! and the two that read answer `None`: nothing of any local is rebound yet,
//! so every path is the projection `path.rs` already makes.

use lus_core::ids::{Lvl, Name, TermId};
use lus_core::value::Value;
use lus_syntax::ast::{PatId, StmtId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `v.f = e;`: the value is bound to a local with no surface name and the
/// field becomes `Rebound`. `body` is the rest of the block, which runs with
/// the record opened.
pub fn rebind(
    ctx: &mut Ctx,
    stmt: StmtId,
    pat: PatId,
    value: TermId,
    expected: &Value,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let _ = (pat, value, expected, body);
    let origin = ctx.origin_of_stmt(stmt);
    let loc = ctx.loc(origin);
    Err(ElabError::not_built_yet(loc, "a rebind of a path"))
}

/// A path inside a binding pattern, `(found, same, v.f) = call;`: it binds a
/// fresh variable in the `match` and then rebinds the field, and answers with
/// the local it bound. `ty` is the type the pattern takes apart, when the
/// caller has worked it out.
pub fn bind_path(ctx: &mut Ctx, pat: PatId, ty: Option<&Value>) -> Elab<Lvl> {
    let _ = ty;
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    Err(ElabError::not_built_yet(
        loc,
        "a pattern that rebinds a path",
    ))
}

/// The local that holds a field of an opened record, and its type. `None`
/// when nothing of that field was rebound, and then the reader makes the
/// `Proj` it would have made.
pub fn read_field(ctx: &Ctx, local: Lvl, field: Name) -> Option<(Lvl, Value)> {
    let _ = (ctx, local, field);
    None
}

/// The value of a whole local whose fields were rebound, put together again
/// (m2c.md C5). `None` when nothing of it was rebound.
pub fn read_whole(ctx: &Ctx, local: Lvl) -> Option<Value> {
    let _ = (ctx, local);
    None
}
