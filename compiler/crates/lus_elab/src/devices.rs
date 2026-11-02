//! The registers of the hardware (`lang.md` 2.2 and 4.2).
//!
//! A declared value whose type is a `Ref(T)` is an address the linker
//! gives. The right to use it is its `Device`, whole: a value of the
//! constructor of `Device`, which `device.lus` does not export, at the type
//! and the address of the declared value and the part 1. It is a global that
//! no name of a program reaches, defined by the checker and bound around the
//! body of `main` and nowhere else.

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, LocalId, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{LetData, Term, Unfold, Written};
use lus_core::value::{Elim, Env, Former, Head, Value};
use lus_core::zonk::zonk;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Defines the `Device` of the global `value` when it is a declared value
/// of type `Ref(T)` that has none yet: `.Device` at its type, its address
/// and the part 1 (`lang.md` 4.2). A cell of static memory is no register:
/// its access is what `main` holds of it. Nothing is defined before
/// `device.lus` defines `Device`.
pub fn declare<'r>(ctx: &mut Ctx<'_, 'r>, value: GlobalId) -> Elab<'r, ()> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(device), Some(ctor), Some(reference)) = (
        builtins.type_con(Known::DeviceDevice),
        builtins.ctor(Known::DeviceDeviceCtorDevice),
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
    let part = crate::statics::whole_part(ctx, Former::Type(device))?;
    let at = ctx.add(Term::Global(value), Origin::CHECKER);
    let at = ctx.eval_in(&Env::empty(), at)?;
    let args = vec![*held, at, part];
    let token = crate::memory::applied(ctx, Former::Type(device), args.clone())?;
    let token = ctx.quote(&token)?;
    let depth = lus_core::ids::Lvl(0);
    let token = zonk(ctx.cx_mut(), depth, token)?;
    // The constructor takes the parameters of its type and no field.
    let mut params = Vec::with_capacity(args.len());
    for arg in &args {
        let param = ctx.quote(arg)?;
        params.push(zonk(ctx.cx_mut(), depth, param)?);
    }
    let head = ctx.add(Term::Ctor(ctor), Origin::CHECKER);
    let params = ctx.cx_mut().store_mut().add_terms(&params);
    let made = ctx.add(Term::App(head, params), Origin::CHECKER);
    let text = format!("the device of `{}`", ctx.text_of(decl.name));
    let name = ctx.made_name(&text);
    let made = ctx.declare_global(
        None,
        GlobalDecl {
            name,
            ty: token,
            body: Some(made),
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
    ctx.cx_mut().signature_mut().set_device(value, made)?;
    Ok(())
}

/// Defines the `Device` of every declared value that has none: the ones
/// declared before `device.lus` was read.
pub fn declare_all<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let count = ctx.cx().signature().global_count();
    for index in 0..count {
        declare(ctx, GlobalId::new(index))?;
    }
    Ok(())
}

/// The body of `main` with the `Device` of every declared value in scope
/// from its first statement, with no name (`lang.md` 4.2): one binding for
/// each around the body, which the search finds by its type.
pub fn under_devices<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let devices: Vec<GlobalId> = ctx
        .cx()
        .signature()
        .devices()
        .map(|(_, device)| device)
        .collect();
    let outer = ctx.mark();
    let mut bound = Vec::with_capacity(devices.len());
    for device in devices {
        let Some(decl) = ctx.cx().signature().global(device).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let ty = ctx.eval_in(&Env::empty(), decl.ty)?;
        let local = ctx.push_bound(None, decl.name, ty, None);
        bound.push((device, decl, local));
    }
    let body = body(ctx);
    ctx.truncate(outer);
    let locals: Vec<LocalId> = bound.iter().map(|(_, _, local)| *local).collect();
    let mut body = ctx.close_over(body?, &locals)?;
    for (device, decl, _) in bound.into_iter().rev() {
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
