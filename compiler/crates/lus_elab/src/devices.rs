//! The registers of the hardware (`lang.md` 2.2 and 4.2).
//!
//! A declared value whose type is a `Ref(T)` is an address the linker
//! gives. The right to use it is its `Device`, whole: a second declared
//! value that no name of a program reaches, bound around the body of `main`
//! and nowhere else.

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{LetData, Term, Unfold, Written};
use lus_core::value::{Elim, Env, Head, Value};
use lus_core::zonk::zonk;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Declares the `Device` of the global `value` when it is a declared value
/// of type `Ref(T)` that has none yet. A cell of static memory is no
/// register: its access is what `main` holds of it. Nothing is declared
/// before `device.lus` declares `Device`.
pub fn declare(ctx: &mut Ctx, value: GlobalId) -> Elab<()> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(device), Some(reference)) = (
        builtins.global(Known::DeviceDevice),
        builtins.global(Known::MemoryRef),
    ) else {
        return Ok(());
    };
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(value).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    if decl.kind != GlobalKind::Extern
        || decl.body.is_some()
        || signature.static_cell(value).is_some()
        || signature.device_of(value).is_some()
    {
        return Ok(());
    }
    let ty = ctx.eval_in(&Env::empty(), decl.ty)?;
    let Value::Rigid(Head::Global(former), spine) = ctx.force(&ty)? else {
        return Ok(());
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(());
    };
    let [held] = args.as_ref() else {
        return Ok(());
    };
    if former != reference {
        return Ok(());
    }
    let part = crate::statics::whole_part(ctx, device)?;
    let at = ctx.add(Term::Global(value), Origin::CHECKER);
    let at = ctx.eval_in(&Env::empty(), at)?;
    let token = crate::memory::applied(ctx, device, vec![held.clone(), at, part])?;
    let token = ctx.quote(&token)?;
    let depth = ctx.depth();
    let token = zonk(ctx.cx_mut(), depth, token)?;
    let text = format!("the device of `{}`", ctx.text_of(decl.name));
    let name = ctx.made_name(&text);
    let made = ctx.declare_global(
        None,
        GlobalDecl {
            name,
            ty: token,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().set_device(value, made)?;
    Ok(())
}

/// Declares the `Device` of every declared value that has none: the ones
/// declared before `device.lus` was read.
pub fn declare_all(ctx: &mut Ctx) -> Elab<()> {
    let count = ctx.cx().signature().global_count();
    for index in 0..count {
        declare(ctx, GlobalId::new(index))?;
    }
    Ok(())
}

/// The body of `main` with the `Device` of every declared value in scope
/// from its first statement, with no name (`lang.md` 4.2): one binding for
/// each around the body, which the search finds by its type.
pub fn under_devices(
    ctx: &mut Ctx,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let devices: Vec<GlobalId> = ctx
        .cx()
        .signature()
        .devices()
        .map(|(_, device)| device)
        .collect();
    let outer = ctx.locals_len();
    let mut bound = Vec::with_capacity(devices.len());
    for device in devices {
        let Some(decl) = ctx.cx().signature().global(device).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let ty = ctx.eval_in(&Env::empty(), decl.ty)?;
        ctx.push_bound(None, decl.name, ty, None);
        bound.push((device, decl));
    }
    let body = body(ctx);
    ctx.truncate_locals(outer);
    let mut body = body?;
    for (device, decl) in bound.into_iter().rev() {
        let value = ctx.add(Term::Global(device), origin);
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name: decl.name,
            ty: decl.ty,
            written: Written::None,
            value,
            body,
        });
        body = ctx.add(Term::Let(id), origin);
    }
    Ok(body)
}
