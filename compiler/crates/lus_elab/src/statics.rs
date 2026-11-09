//! Cells of static memory (`lang.md` 2.2, 2.15 and 4.2).
//!
//! A definition at the top level whose value is a call of `memory.static`
//! makes a cell. Its name is a declared value of type `Pointer(T)`: a new
//! address that only its type speaks of, so two cells are never the same
//! term. The access to the cell is a second declared value that no name of
//! a program reaches, bound around the body of `main` and nowhere else.

use lus_core::value::{Env, Former, Value};
use lus_core::zonk::zonk;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::{GlobalDecl, GlobalKind, StaticCell};
use lus_term::term::{LetData, Term, Unfold, Written};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::items::ItemRef;

/// Declares the cell that the value of a definition makes. `term` is that
/// value, a call of `memory.static` with every unknown written out, and `ty`
/// is its type, `Pointer(T)`.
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
/// is a name of type Pointer(T) with its whole access (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::top::define`.
pub fn define<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: ItemRef,
    name: Name,
    term: TermId,
    ty: &Value<'r>,
) -> Elab<'r, ()> {
    let malformed = || ElabError::Core(CoreError::Malformed);
    let builtins = *ctx.cx().signature().builtins();
    let (Some(maker), Some(access), Some(init)) = (
        builtins.global(Known::MemoryStatic),
        builtins.global(Known::MemoryAccess),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let store = ctx.cx().store();
    let Some(Term::App(head, args)) = store.term(term) else {
        return Err(malformed());
    };
    if !matches!(store.term(head), Some(Term::Global(id, _)) if id == maker) {
        return Err(malformed());
    }
    let &[held, value] = store.terms(args) else {
        return Err(malformed());
    };
    // What the checker computed of the argument stands there already: a
    // value form as it is written, or a `constant` with the value form it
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
            let global = ctx.declare_item(item, name, ty, GlobalKind::Extern)?;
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
    let content = lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![held_value, content]),
    );
    let at = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let at = ctx.eval_in(&Env::empty(), at)?;
    let token = crate::memory::applied(ctx, access, vec![held_value, at, content, part])?;
    let token = ctx.quote(&token)?;
    let token = zonk(ctx.cx_mut(), depth, token)?;
    let text = format!("the access to `{}`", ctx.text_of(name));
    let access_name = ctx.made_name(&text);
    let access = ctx.declare_global(
        None,
        GlobalDecl::new(
            access_name,
            token,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        ),
    )?;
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
pub(crate) fn whole_part<'r>(ctx: &mut Ctx<'_, 'r>, former: Former) -> Elab<'r, Value<'r>> {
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
        Former::Type(former) => signature.type_con(former).ok_or_else(bad)?.own_params,
    };
    let default = store
        .telescope(telescope)
        .and_then(|binders| binders.last())
        .and_then(|binder| binder.default.given())
        .ok_or_else(bad)?;
    // The default of the part mentions no binder before it.
    ctx.eval_in(&Env::empty(), default)
}

/// The body of `main` with the access to every cell of static memory in
/// scope from its first statement, with no name (`lang.md` 4.2): one binding
/// for each around the body, which the search finds by its type.
///
/// # Cost
///
/// Walks every cell of static memory the program has, not only the ones `body`
/// names: it evaluates the type of each access with [`Ctx::eval_in`], pushes a
/// local for each, and then wraps the term `body` gives in one `Let` for each,
/// innermost last. Linear in the number of cells, once for each call;
/// [`crate::function::infer_function_of_class`] calls it once for `main`. It runs
/// `body` once.
///
/// # Invariants
///
/// The locals it pushes are dropped before it returns, on an error as on
/// success, so the context is as it was. The accesses are bound in the order the
/// signature lists the cells.
///
/// # Called by
///
/// [`crate::function::infer_function_of_class`].
pub fn under_accesses<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let cells: Vec<GlobalId> = ctx
        .cx()
        .signature()
        .statics()
        .map(|(_, cell)| cell.access)
        .collect();
    let outer = ctx.locals_len();
    let mut bound = Vec::with_capacity(cells.len());
    for access in cells {
        let Some(decl) = ctx.cx().signature().global(access).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        // The access stands at an instance of its block, as any mention
        // outside it does, and its type at that instance (`lang.md` 1.4).
        let (value, ty) = crate::generalize::mention(ctx, access, origin)?;
        let written = ctx.quote(&ty)?;
        ctx.push_bound(None, decl.name, ty, None);
        bound.push((decl.name, value, written));
    }
    let body = body(ctx);
    ctx.truncate_locals(outer);
    let mut body = body?;
    for (name, value, ty) in bound.into_iter().rev() {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name,
            ty,
            written: Written::None,
            value,
            body,
        });
        body = ctx.add(Term::Let(id), origin);
    }
    Ok(body)
}
