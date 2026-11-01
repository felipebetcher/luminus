//! Cells of static memory (`lang.md` 2.2, 2.15 and 4.2).
//!
//! A definition at the top level whose value is a call of `memory.static`
//! makes a cell. Its name is a declared value of type `Ref(T)`: a new
//! address that only its type speaks of, so two cells are never the same
//! term. The access to the cell is a second declared value that no name of
//! a program reaches, bound around the body of `main` and nowhere else.

use lus_core::error::CoreError;
use lus_core::ids::{Name, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::{GlobalDecl, GlobalKind, StaticCell};
use lus_core::term::{Term, Unfold};
use lus_core::value::{Env, Former, Value};
use lus_core::zonk::zonk;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::items::ItemRef;

/// Declares the cell that the value of a definition makes. `term` is that
/// value, a call of `memory.static` with every unknown written out, and `ty`
/// is its type, `Ref(T)`.
///
/// # Cost
///
/// Reads the value of `term` once: it evaluates the held type and the value with
/// [`Ctx::eval_in`], names the content with [`crate::content::as_named`] (a walk
/// of the value), and builds the type of the access. It quotes the declared type
/// and the type of the access, and zonks each, so it walks both types as trees
/// with [`lus_core::zonk::zonk`], which walks the whole term on every call. It
/// calls each of those once per cell, so the cost is linear in the sizes of the
/// type and of the value the cell starts with.
///
/// # Invariants
///
/// Declares two globals for each cell and never one for a cell it was given
/// before: the name when no declared type made it, and always the access. The
/// access has no name a program can write, so two cells never share an access.
///
/// # Mirrors
///
/// `lus_kernel::statics::check_cell` checks this again: a cell of static memory
/// is a name of type Ref(T) with its whole access (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::top::define`.
pub fn define(ctx: &mut Ctx, item: ItemRef, name: Name, term: TermId, ty: &Value) -> Elab<()> {
    let malformed = || ElabError::Core(CoreError::Malformed);
    let builtins = *ctx.cx().signature().builtins();
    let (Some(maker), Some(access), Some(init)) = (
        builtins.global(Known::MemoryStatic),
        builtins.global(Known::MemoryAccess),
        builtins.ctor(Known::PreludeContentCtorInit),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let store = ctx.cx().store();
    let Some(Term::App(head, args)) = store.term(term) else {
        return Err(malformed());
    };
    if store.term(head) != Some(Term::Global(maker)) {
        return Err(malformed());
    }
    let &[held, value] = store.terms(args) else {
        return Err(malformed());
    };
    // What the checker computed of the argument stands there already: a
    // value form as it is written, or a `const` with the value form it
    // computes to (`lang.md` 2.15).
    let origin = store.origin(term).unwrap_or(Origin::CHECKER);
    let depth = ctx.depth();
    let global = match ctx.global_of_item(item) {
        // A declared type made the global already: it is the cell from here
        // on, a name with no body.
        Some(global) => {
            ctx.cx_mut().signature_mut().set_global_declared(global)?;
            global
        }
        None => {
            let ty = ctx.quote(ty)?;
            let ty = zonk(ctx.cx_mut(), depth, ty)?;
            let global = ctx.declare_item(item, name, ty, GlobalKind::Extern);
            ctx.set_definition_global(global);
            global
        }
    };
    // The access is whole and says what the cell starts with: with
    // `memory.static(value = 0, T = u64)` it is `Access(counter, 0)`
    // (`lang.md` 4.2).
    let part = whole_part(ctx, Former::Global(access))?;
    let held_value = ctx.eval_in(&Env::empty(), held)?;
    let content = ctx.eval_in(&Env::empty(), value)?;
    // A literal is named in a type as the list of its full cells
    // (`lang.md` 2.10).
    let content = crate::content::as_named(ctx, &held_value, content)?;
    let content = Value::Ctor(init, std::rc::Rc::from(vec![held_value.clone(), content]));
    let at = ctx.add(Term::Global(global), origin);
    let at = ctx.eval_in(&Env::empty(), at)?;
    let token = crate::memory::applied(ctx, access, vec![held_value, at, content, part])?;
    let token = ctx.quote(&token)?;
    let token = zonk(ctx.cx_mut(), depth, token)?;
    let text = format!("the access to `{}`", ctx.text_of(name));
    let access_name = ctx.made_name(&text);
    let access = ctx.declare_global(
        None,
        GlobalDecl {
            name: access_name,
            ty: token,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().set_static(
        global,
        StaticCell {
            ty: held,
            value,
            access,
        },
    )?;
    Ok(())
}

/// Part 1, as the declaration of `Access` writes the part a call leaves out.
/// The same of any former whose last binder is its part: of a `type`, the
/// last of its parameters.
///
/// # Cost
///
/// One lookup of the declaration, one walk down its binders to the last, and one
/// [`Ctx::eval_in`] of the default of that binder, which mentions no binder
/// before it. Constant in the program.
///
/// # Called by
///
/// [`crate::devices::declare`], [`crate::statics::define`].
pub(crate) fn whole_part(ctx: &mut Ctx, former: Former) -> Elab<Value> {
    let bad = || ElabError::Core(CoreError::BadId);
    let signature = ctx.cx().signature();
    let store = ctx.cx().store();
    let telescope = match former {
        Former::Global(access) => {
            let ty = signature.global(access).ok_or_else(bad)?.ty;
            let Some(Term::Pi(telescope, _, _)) = store.term(ty) else {
                return Err(bad());
            };
            telescope
        }
        Former::Type(former) => signature.type_con(former).ok_or_else(bad)?.params,
    };
    let default = store
        .telescope(telescope)
        .and_then(|binders| binders.last())
        .and_then(|binder| binder.default)
        .ok_or_else(bad)?;
    // The default of the part mentions no binder before it.
    ctx.eval_in(&Env::empty(), default)
}
