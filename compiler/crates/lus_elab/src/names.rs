//! What a name of an expression reaches: a local, a global, or an error; and
//! what a constructor `.name` reaches in the type its place gives.
//!
//! A bare name is never a constructor (`lang.md` 2.3): the locals are tried
//! first, then the top level, then the roots, which are no value. A
//! constructor is written `.name` and is looked up in the expected or matched
//! type only, with no look-through.

use lus_core::value::Value;
use lus_diag::codes::{self};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Arg, Expr, ExprId, FieldPat, Ident, Pat, PatId, Range};
use lus_syntax::intern::Symbol;
use lus_term::ids::{CtorId, GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_term::term::Binder;

use crate::closest::closest;
use crate::ctx::{Ctx, FromModule, LocalKind, Position};
use crate::error::{Elab, ElabError, NotCheckedBecause};
use crate::items::ItemRef;
use crate::lookup::{Head, MemberError, Scoped, module_of_path};
use crate::session::ModuleId;

/// What a name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resolved {
    /// A local, by its place in the scope.
    Local(usize),
    /// A top-level definition, an `external` or an `axiom`.
    Global(GlobalId),
}

/// The constructor `.name` reaches in the type its place gives, if any. The
/// type has to force to an inductive type with a constructor of that name that
/// is visible here (`lang.md` 2.3).
pub fn constructor_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    sym: Symbol,
) -> Elab<'r, Option<CtorId>> {
    let forced = ctx.force(expected)?;
    let Value::TypeCon(type_con, ..) = forced else {
        return Ok(None);
    };
    let Some(ctor) = ctx.ctor_of(type_con, sym) else {
        return Ok(None);
    };
    if !ctx.ctor_is_visible(type_con, ctor) {
        return Ok(None);
    }
    Ok(Some(ctor))
}

/// `Type.name` as a value or as the callee of a call: the constructor `name`
/// of the type `Type` names, applied to `arguments` (`lang.md` 2.3). `None` when
/// `callee` is no path whose base is a type in scope, and then it is some
/// other path. A type that has no constructor of that name is LUS2024.
///
/// The type is the one `Type` names, its parameters and indices unknowns that
/// the entries and the expected type solve; where the expected type is that
/// same type, it is taken whole, as `.name` would take it.
pub fn type_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Expr::Path { base, field } = ctx.expr(callee) else {
        return Ok(None);
    };
    let Some(type_con) = type_of_base(ctx, base)? else {
        return Ok(None);
    };
    let Some(ctor) = ctx
        .ctor_of(type_con, field.sym)
        .filter(|ctor| ctx.ctor_is_visible(type_con, *ctor))
    else {
        return Err(no_such_constructor_of(ctx, field, type_con));
    };
    let origin = ctx.origin_of_expr(expr);
    let same = match expected {
        Some(expected) => match ctx.force(expected)? {
            Value::TypeCon(found, ..) if found == type_con => Some(*expected),
            _ => None,
        },
        None => None,
    };
    let ty = match same {
        Some(ty) => ty,
        None => {
            let ty = open_type(ctx, type_con, origin)?;
            if let Some(expected) = expected {
                ctx.unify(origin, &ty, expected)?;
            }
            ty
        }
    };
    let term = crate::inductive::check_constructor(ctx, expr, ctor, args, &ty)?;
    Ok(Some((term, ty)))
}

/// The type a base of a path names, when it names one: a name of the file or
/// of the prelude that nothing local hides, a name a block bound to one, or a
/// `public` name of a module (`lang.md` 2.3 and 2.9).
fn type_of_base<'r>(ctx: &mut Ctx<'_, 'r>, base: ExprId) -> Elab<'r, Option<TypeConId>> {
    let item = match ctx.expr(base) {
        Expr::Name(name) => {
            if let Some(at) = ctx.lookup_local(name.sym) {
                return match local_module_name(ctx, at) {
                    Some(FromModule::Global(global)) => Ok(global_type_con(ctx, global)),
                    _ => Ok(None),
                };
            }
            let module = ctx.module();
            match ctx.session().lookup(module, ctx.statement(), name.sym) {
                Some(Head::Item(item)) => item,
                _ => return Ok(None),
            }
        }
        Expr::Path { base: inner, field } => {
            let Some(target) = module_of(ctx, inner)? else {
                return Ok(None);
            };
            match ctx.session().member(target, field.sym) {
                Ok(Head::Item(item)) => item,
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    if let Some(type_con) = ctx.type_of_item(item) {
        return Ok(Some(type_con));
    }
    // A name bound to a type of another module, `Shade = case.shade.Shade;`.
    Ok(ctx
        .global_of_item(item)
        .and_then(|global| global_type_con(ctx, global)))
}

/// The type former a global stands for, when its value is one with no
/// argument applied.
fn global_type_con<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId) -> Option<TypeConId> {
    let term = lus_core::make::add_global(ctx.cx_mut(), global, Origin::CHECKER);
    let value = ctx.eval(term).ok()?;
    match ctx.force(&value).ok()? {
        Value::TypeCon(type_con, args, ..) if args.is_empty() => Some(type_con),
        _ => None,
    }
}

/// A type former applied to unknowns for its parameters and its indices. They
/// stand in an erased position.
fn open_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    origin: Origin,
) -> Elab<'r, Value<'r>> {
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    let mut binders: Vec<Binder> = Vec::new();
    for telescope in [decl.own_params, decl.own_indices] {
        let Some(found) = ctx.cx().store().telescope(telescope) else {
            return Err(ElabError::Core(lus_term::error::CoreError::BadId));
        };
        binders.extend_from_slice(found);
    }
    // A new mention, whose parameters and indices are read at its levels
    // (`lang.md` 1.4).
    let levels = lus_core::make::levels(ctx.cx(), lus_core::make::Owner::Former(type_con));
    let read = lus_core::eval::read_former(ctx.cx(), type_con, levels)?;
    let was = ctx.set_position(Position::Erased);
    let made: Elab<Vec<Value>> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = read.env;
        let mut args = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let (_, value) = ctx.fresh_meta(&ty, origin)?;
            env = env.push(ctx.cx().region(), value);
            args.push(value);
        }
        Ok(args)
    })(ctx);
    ctx.set_position(was);
    Ok(Value::TypeCon(
        type_con,
        ctx.cx().region().run(made?),
        levels,
    ))
}

/// LUS2024 for `Type.name` where the type has no constructor of that name.
fn no_such_constructor_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    type_con: TypeConId,
) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let owner = type_name(ctx, type_con).shown;
    let ctors = visible_ctors(ctx, type_con);
    let listed = ctors
        .iter()
        .map(|ctor| format!("`.{ctor}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let message = if ctors.is_empty() {
        format!("`{owner}` has no constructor `{text}`, and none at all")
    } else {
        format!("`{owner}` has no constructor `{text}`: it has {listed}")
    };
    let near = {
        let borrowed: Vec<&str> = ctors.iter().map(String::as_str).collect();
        closest(&text, &borrowed)
    };
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = Diagnostic::new(codes::UNKNOWN_CONSTRUCTOR, loc, message)
        .with_data("name", Data::str(text))
        .with_data("expected", Data::str(owner))
        .with_data(
            "constructors",
            Data::List(ctors.into_iter().map(Data::Str).collect()),
        );
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// How a message writes a type former from where the checker stands.
pub struct TypeName {
    /// As a message shows it: the bare name when it reaches the type here,
    /// and otherwise the last name of its module and then its own, `shade.Shade`
    /// (`lang.md` 2.9).
    pub shown: String,
    /// As a program writes it here, when it can: the bare name, or the path
    /// from a root, `case.shade.Shade`.
    pub written: Option<String>,
}

/// How a type former is named from the module being checked.
pub fn type_name<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> TypeName {
    let Some(decl) = ctx.cx().signature().type_con(type_con) else {
        return TypeName {
            shown: "?".to_string(),
            written: None,
        };
    };
    let bare = ctx.text_of(decl.name);
    let Some(info) = ctx.type_info(type_con) else {
        return TypeName {
            shown: bare.clone(),
            written: Some(bare),
        };
    };
    let owner = info.module;
    let is_pub = info.is_pub;
    let here = ctx.module();
    let reaches = owner == here || bare_reaches(ctx, owner, type_con);
    if reaches {
        return TypeName {
            shown: bare.clone(),
            written: Some(bare),
        };
    }
    let session = ctx.session();
    let module = session.name_of(owner);
    let shown = format!("{}.{bare}", session.short_name(owner));
    // A path from a root reaches a `public` name of a module under a root.
    let rooted = module
        .split('.')
        .next()
        .is_some_and(|root| module.contains('.') && session.is_root(root));
    let written = (is_pub && rooted).then(|| format!("{module}.{bare}"));
    TypeName { shown, written }
}

/// Whether the bare name of a type reaches that type here.
fn bare_reaches<'r>(ctx: &Ctx<'_, 'r>, owner: ModuleId, type_con: TypeConId) -> bool {
    let session = ctx.session();
    let found = session
        .items(owner)
        .iter()
        .enumerate()
        .find(|(index, _)| {
            let item = ItemRef {
                module: owner,
                index: u32::try_from(*index).unwrap_or(u32::MAX),
            };
            ctx.type_of_item(item) == Some(type_con)
        })
        .map(|(_, item)| item.name.sym);
    let Some(sym) = found else {
        return false;
    };
    if ctx.lookup_local(sym).is_some() {
        return false;
    }
    let module = ctx.module();
    match ctx.session().lookup(module, ctx.statement(), sym) {
        Some(Head::Item(item)) => ctx.type_of_item(item) == Some(type_con),
        _ => false,
    }
}

/// What a name of an expression reaches: a local, then a name of the top
/// level. A bare name is never a constructor (`lang.md` 2.3).
pub fn resolve<'r>(ctx: &mut Ctx<'_, 'r>, name: Ident) -> Elab<'r, Resolved> {
    if let Some(at) = ctx.lookup_local(name.sym) {
        return match local_module_name(ctx, at) {
            Some(FromModule::Global(global)) => Ok(Resolved::Global(global)),
            Some(FromModule::Module(target)) => Err(module_has_no_type(ctx, name.span, target)),
            None => Ok(Resolved::Local(at)),
        };
    }
    // The top level, after locals have been checked: the names of the file,
    // then those of the prelude (`lang.md` 2.9).
    let module = ctx.module();
    match ctx.session().lookup(module, ctx.statement(), name.sym) {
        Some(Head::Item(item)) => return global_of(ctx, item),
        Some(Head::Module(target)) => return Err(module_has_no_type(ctx, name.span, target)),
        None => {}
    }
    // A root, which nothing of the file hides here and which is no value.
    if ctx.session().is_root(ctx.text(name.sym)) {
        return Err(root_as_value(ctx, name));
    }
    Err(unknown(ctx, name))
}

/// LUS1010: a root written where a value is asked. A root is a directory, the
/// head of a path and never a value (`lang.md` 2.9).
fn root_as_value<'r>(ctx: &Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::MODULE_WHERE_A_TYPE_IS_ASKED,
            loc,
            format!("`{text}` is a root: a root is the head of a path, not a value"),
        )
        .with_data("root", Data::str(text)),
    )
}

/// What a local a block bound from a module stands for, when it is one.
fn local_module_name<'r>(ctx: &Ctx<'_, 'r>, at: usize) -> Option<FromModule> {
    match ctx.local(at)?.kind {
        LocalKind::FromModule(target) => Some(target),
        _ => None,
    }
}

/// The module an expression names, when it names one: a name bound to a
/// module, a path from a root that nothing in scope hides, such as `std.array_list`,
/// or a field of a module that is itself a module (`lang.md` 2.9). Anything
/// else is a value, and `None`.
pub fn module_of<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Option<ModuleId>> {
    Ok(module_named(ctx, expr))
}

/// The module a path names, read only.
fn module_named<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<ModuleId> {
    let ast = ctx.ast()?;
    let session = ctx.session();
    let module = ctx.module();
    let at = ctx.statement();
    let locals = ctx;
    let mut scoped = |sym: Symbol| {
        if let Some(found) = locals.lookup_local(sym) {
            return match local_module_name(locals, found) {
                Some(FromModule::Module(target)) => Scoped::Module(target),
                _ => Scoped::Value,
            };
        }
        match session.in_file(module, at, sym) {
            Some(Head::Module(target)) => Scoped::Module(target),
            Some(Head::Item(_)) => Scoped::Value,
            None => Scoped::Outside,
        }
    };
    module_of_path(session, module, ast, expr, &mut scoped)
}

/// The global that a name, or a path from a module, names: what `resolve`
/// and `member` give, read only, with no error built for a name that names
/// none. A caller that only asks whether a callee is a global, as a hoist
/// does for every call it looks at, reads it here and leaves nothing behind.
pub fn global_named<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<GlobalId> {
    match ctx.expr(expr) {
        Expr::Name(name) => {
            if let Some(at) = ctx.lookup_local(name.sym) {
                return match local_module_name(ctx, at) {
                    Some(FromModule::Global(global)) => Some(global),
                    _ => None,
                };
            }
            match ctx
                .session()
                .lookup(ctx.module(), ctx.statement(), name.sym)
            {
                Some(Head::Item(item)) => ctx.global_of_item(item),
                _ => None,
            }
        }
        Expr::Path { base, field } => {
            let target = module_named(ctx, base)?;
            match ctx.session().member(target, field.sym) {
                Ok(Head::Item(item)) => ctx.global_of_item(item),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The inductive type that a name, or a path from a module, names, read as
/// [`global_named`] reads a global.
pub fn type_named<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<lus_term::ids::TypeConId> {
    let item = match ctx.expr(expr) {
        Expr::Name(name) => {
            if ctx.lookup_local(name.sym).is_some() {
                return None;
            }
            match ctx
                .session()
                .lookup(ctx.module(), ctx.statement(), name.sym)
            {
                Some(Head::Item(item)) => item,
                _ => return None,
            }
        }
        Expr::Path { base, field } => {
            let target = module_named(ctx, base)?;
            match ctx.session().member(target, field.sym) {
                Ok(Head::Item(item)) => item,
                _ => return None,
            }
        }
        _ => return None,
    };
    ctx.type_of_item(item)
}

/// LUS1010: a module where a type is asked. A module has no type that can be
/// written, so it stands only where no type is asked: the right side of a
/// definition, the head of a path, the right side of a pattern (`lang.md`
/// 2.9).
pub fn module_has_no_type<'r>(ctx: &Ctx<'_, 'r>, span: Span, target: ModuleId) -> ElabError<'r> {
    let session = ctx.session();
    let module = session.name_of(target).to_string();
    let loc = ctx.loc_of_span(span);
    let path = session
        .sources
        .text(loc.file)
        .get(span.range())
        .unwrap_or_default()
        .to_string();
    ElabError::of(
        Diagnostic::new(
            codes::MODULE_WHERE_A_TYPE_IS_ASKED,
            loc,
            "a module has no type: bind it, or reach a field",
        )
        .with_data("path", Data::str(path))
        .with_data("module", Data::str(module)),
    )
}

/// The error of `.name` where the type its place gives has no constructor of
/// that name: LUS2024 with the constructors of that type, and LUS2025 when
/// nothing gives the type (`lang.md` 2.3).
pub fn no_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    expected: &Value<'r>,
) -> ElabError<'r> {
    // The type may have a constructor of that name that its module does not
    // export: that is what the error says (`lang.md` 2.9). A type with
    // parameters left out is read through its former.
    let former = match ctx.force(expected) {
        Ok(Value::TypeCon(type_con, ..)) => Some(type_con),
        Ok(Value::TupleTy(closure, _)) => some_type_former(ctx, &closure),
        _ => None,
    };
    if let Some(type_con) = former
        && let Some(hidden) = hidden_ctor(ctx, type_con, name)
    {
        return hidden;
    }
    let forced = match ctx.force(expected) {
        Ok(forced) => forced,
        Err(error) => return error,
    };
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let names = ctx.names();
    let mut shown = ctx.show(&forced, &names);
    // The content of an empty cell is no value of any type the program
    // computes with: it stands only for a field of a constructor written
    // into a cell (`lang.md` 2.10, 2.11).
    if text == "Uninitialized" {
        if let Value::TypeCon(type_con, ..) = &forced {
            shown = named_from_here(ctx, *type_con, shown);
        }
        let message = format!(
            "`.Uninitialized` is the content of an empty cell, and no value of `{shown}`: a value is never half built, and `.Uninitialized` stands only for a field of a constructor written into a cell, `mutable p.dereference = .C(f = .Uninitialized);` or `m: T = .C(f = .Uninitialized);`"
        );
        return ElabError::of(
            Diagnostic::new(codes::UNKNOWN_CONSTRUCTOR, loc, message)
                .with_data("name", Data::str(text))
                .with_data("expected", Data::str(shown)),
        );
    }
    let (message, ctors) = match &forced {
        Value::TypeCon(type_con, ..) => {
            shown = named_from_here(ctx, *type_con, shown);
            let ctors = visible_ctors(ctx, *type_con);
            let listed = ctors
                .iter()
                .map(|ctor| format!("`.{ctor}`"))
                .collect::<Vec<_>>()
                .join(", ");
            let message = if ctors.is_empty() {
                format!("`.{text}` is no constructor of `{shown}`, which has none")
            } else {
                format!("`.{text}` is no constructor of `{shown}`: it has {listed}")
            };
            (message, ctors)
        }
        Value::TupleTy(..) => (
            format!(
                "`.{text}` stands where the tuple type `{shown}` is expected, and a tuple type has no constructors"
            ),
            Vec::new(),
        ),
        Value::Flex(..) => return nothing_gives_its_type(ctx, name),
        _ => (
            format!("`.{text}` stands where `{shown}` is expected, which has no constructors"),
            Vec::new(),
        ),
    };
    let near = {
        let borrowed: Vec<&str> = ctors.iter().map(String::as_str).collect();
        closest(&text, &borrowed)
    };
    let mut diagnostic = Diagnostic::new(codes::UNKNOWN_CONSTRUCTOR, loc, message)
        .with_data("name", Data::str(text))
        .with_data("expected", Data::str(shown))
        .with_data(
            "constructors",
            Data::List(ctors.into_iter().map(Data::Str).collect()),
        );
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// The former of a some-type, the type of its last field, `ArrayList` of
/// `ArrayList(T = u64)` (`lang.md` 2.3 and 2.13). `None` for any other tuple type.
fn some_type_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closure: &lus_core::value::Closure<'r>,
) -> Option<TypeConId> {
    let binders = ctx.cx().store().telescope(closure.telescope)?.to_vec();
    if !lus_core::check::tokens::is_some_type(ctx.cx(), &binders) {
        return None;
    }
    let (last, left) = binders.split_last()?;
    let mut env = closure.env;
    for _ in left {
        let level = Lvl(env.len());
        env = env.push(ctx.cx().region(), Value::var(level));
    }
    let ty = ctx.eval_in(&env, last.ty).ok()?;
    match ctx.force(&ty).ok()? {
        Value::TypeCon(type_con, ..) => Some(type_con),
        _ => None,
    }
}

/// LUS1005: `.name` is a constructor of the type its place gives, and the
/// module of the type does not export it (`lang.md` 2.9). `None` when the
/// type has no constructor of that name.
fn hidden_ctor<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId, name: Ident) -> Option<ElabError<'r>> {
    let info = ctx.type_info(type_con)?;
    let found = info.ctors.iter().find(|found| found.sym == name.sym)?;
    if ctx.ctor_is_visible(type_con, found.ctor) {
        return None;
    }
    let text = ctx.text(name.sym).to_string();
    let owner = ctx.session().name_of(info.module).to_string();
    let shown = type_name(ctx, type_con).shown;
    Some(ElabError::of(
        Diagnostic::new(
            codes::NAME_NOT_PUB,
            ctx.loc_of_span(name.span),
            format!(
                "`.{text}` is a constructor of `{shown}` that `{owner}` does not export: build it with a function of `{owner}`"
            ),
        )
        .with_data("name", Data::str(text))
        .with_data("module", Data::str(owner)),
    ))
}

/// A type as the printer wrote it, with its former named as a message names it
/// from here: `shade.Shade(..)` for a type of another module that its bare
/// name does not reach (`lang.md` 2.9).
pub fn named_from_here<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId, shown: String) -> String {
    let named = type_name(ctx, type_con).shown;
    let Some(decl) = ctx.cx().signature().type_con(type_con) else {
        return shown;
    };
    let bare = ctx.text_of(decl.name);
    match shown.strip_prefix(bare.as_str()) {
        Some(rest) if rest.is_empty() || rest.starts_with('(') => format!("{named}{rest}"),
        _ => shown,
    }
}

/// The names of the constructors of a type that are visible here, in the
/// order of the declaration.
pub fn visible_ctors<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> Vec<String> {
    let Some(info) = ctx.type_info(type_con) else {
        return Vec::new();
    };
    info.ctors
        .iter()
        .filter(|found| ctx.ctor_is_visible(type_con, found.ctor))
        .map(|found| ctx.text(found.sym).to_string())
        .collect()
}

/// LUS2025: `.name` where nothing gives its type: no expected type, or one
/// that is still unknown. The message offers `Type.name` for each type in
/// scope that has a constructor of that name (`lang.md` 2.3).
pub fn nothing_gives_its_type<'r>(ctx: &mut Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let found: Vec<TypeConId> = ctx
        .types_with_ctor(name.sym)
        .iter()
        .filter(|(type_con, ctor)| ctx.ctor_is_visible(*type_con, *ctor))
        .map(|(type_con, _)| *type_con)
        .collect();
    // Each type as this module writes it, and only the ones it can write.
    let mut owners: Vec<String> = found
        .iter()
        .filter_map(|type_con| type_name(ctx, *type_con).written)
        .collect();
    owners.dedup();
    let full: Vec<String> = owners
        .iter()
        .map(|owner| format!("`{owner}.{text}`"))
        .collect();
    let message = if full.is_empty() {
        format!("nothing here gives `.{text}` its type: declare the type of the binding")
    } else {
        format!(
            "nothing here gives `.{text}` its type: write {}, or declare the type of the binding",
            full.join(" or ")
        )
    };
    ElabError::of(
        Diagnostic::new(
            codes::CONSTRUCTOR_WITH_NOTHING_TO_GIVE_ITS_TYPE,
            loc,
            message,
        )
        .with_data("name", Data::str(text))
        .with_data(
            "types",
            Data::List(owners.into_iter().map(Data::Str).collect()),
        ),
    )
}

/// `module.name`: the `public` name of that module, which is a field of it
/// (`lang.md` 2.9).
pub fn member<'r>(ctx: &mut Ctx<'_, 'r>, target: ModuleId, field: Ident) -> Elab<'r, Resolved> {
    match ctx.session().member(target, field.sym) {
        Ok(Head::Item(item)) => global_of(ctx, item),
        Ok(Head::Module(module)) => Err(module_has_no_type(ctx, field.span, module)),
        Err(MemberError::Unknown) => {
            let text = ctx.text(field.sym).to_string();
            let session = ctx.session();
            let message = format!("`{}` has no `{text}`", session.short_name(target));
            let module = session.name_of(target).to_string();
            let closest = session.near_names(target, field.sym);
            let loc = ctx.loc_of_span(field.span);
            Err(not_found(loc, message, &text, &module, closest))
        }
        Err(MemberError::NotPub { module, span }) => {
            let text = ctx.text(field.sym).to_string();
            let owner = ctx.session().name_of(module).to_string();
            let loc = ctx.loc_of_span(field.span);
            let mut diagnostic = Diagnostic::new(
                codes::NAME_NOT_PUB,
                loc,
                format!("`{text}` is not `public` in `{owner}`"),
            )
            .with_data("name", Data::str(text.clone()))
            .with_data("module", Data::str(owner));
            if let Some(file) = ctx.session().module(module).map(|found| found.file) {
                diagnostic = diagnostic.with_note(
                    Loc::new(file, span),
                    format!("`{text}` is defined here without `public`"),
                );
            }
            Err(ElabError::of(diagnostic))
        }
        // The module was not checked, and why was reported already.
        Err(MemberError::NotChecked) => Err(ElabError::NotChecked(NotCheckedBecause::Member {
            module: target,
            name: field.sym,
        })),
    }
}

/// The global an item declares. An item whose definition failed and that
/// declared no type leaves the definition that mentions it not checked
/// (`lang.md` section 8).
fn global_of<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef) -> Elab<'r, Resolved> {
    match ctx.global_of_item(item) {
        Some(global) => Ok(Resolved::Global(global)),
        None => Err(ElabError::NotChecked(NotCheckedBecause::Item(item))),
    }
}

/// LUS1004 for a bare name.
fn unknown<'r>(ctx: &mut Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let module = ctx.session().name_of(ctx.module()).to_string();
    let loc = ctx.loc_of_span(name.span);
    let near = near_names(ctx, &text);
    let message = format!("`{text}` is not a name in scope");
    not_found(loc, message, &text, &module, near)
}

/// LUS1004 with the near names, if there are any.
fn not_found<'r>(
    loc: Loc,
    message: String,
    text: &str,
    module: &str,
    near: Vec<String>,
) -> ElabError<'r> {
    let mut diagnostic = Diagnostic::new(codes::UNKNOWN_NAME, loc, message)
        .with_data("name", Data::str(text))
        .with_data("where", Data::str(module));
    if !near.is_empty() {
        diagnostic = diagnostic.with_data(
            "closest",
            Data::List(near.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// The names that are worth offering for one that was not found: the locals,
/// the names of this file that are in scope, and the `public` names of the
/// prelude and of the fixed integers module.
fn near_names<'r>(ctx: &Ctx<'_, 'r>, text: &str) -> Vec<String> {
    let mut candidates: Vec<String> = Vec::new();
    for local in ctx.locals() {
        if let Some(sym) = local.sym {
            candidates.push(ctx.text(sym).to_string());
        }
    }
    let session = ctx.session();
    let at = ctx.statement();
    for item in session.items(ctx.module()) {
        if at > item.in_scope_after {
            candidates.push(session.interner.get(item.name.sym).to_string());
        }
    }
    for bound in session.bound(ctx.module()) {
        if at > bound.in_scope_after {
            candidates.push(session.interner.get(bound.name.sym).to_string());
        }
    }
    for target in session.silent_modules(ctx.module()) {
        for name in session.pub_names(target) {
            candidates.push(session.interner.get(name).to_string());
        }
    }
    candidates.sort();
    candidates.dedup();
    let borrowed: Vec<&str> = candidates.iter().map(String::as_str).collect();
    closest(text, &borrowed)
}

/// A binding in a block whose value is a module: a name binds the module,
/// and a tuple pattern takes fields of it by name, in any order (`lang.md`
/// 2.9). Any other pattern asks the module for a type.
pub fn bind_module<'r>(
    ctx: &mut Ctx<'_, 'r>,
    pat: PatId,
    value: ExprId,
    target: ModuleId,
) -> Elab<'r, ()> {
    match ctx.pat(pat) {
        Pat::Name(name) => {
            let text = ctx.name(name.sym);
            ctx.push_from_module(name.sym, text, FromModule::Module(target));
            Ok(())
        }
        Pat::Tuple(fields) => {
            let fields = ctx
                .ast()
                .map_or_else(Vec::new, |ast| ast.field_pats(fields).to_vec());
            let alone = fields.len() == 1;
            for field in fields {
                let (label, bound) = module_entry(ctx, &field, alone)?;
                let taken = match ctx.session().member(target, label.sym) {
                    Ok(Head::Module(module)) => FromModule::Module(module),
                    Ok(Head::Item(item)) => match global_of(ctx, item)? {
                        Resolved::Global(global) => FromModule::Global(global),
                        _ => continue,
                    },
                    Err(_) => {
                        // `member` says why, with the errors of a path.
                        member(ctx, target, label)?;
                        continue;
                    }
                };
                let text = ctx.name(bound.sym);
                ctx.push_from_module(bound.sym, text, taken);
            }
            Ok(())
        }
        _ => {
            let span = ctx
                .ast()
                .map_or_else(|| Span::empty(0), |ast| ast.expr_span(value));
            Err(module_has_no_type(ctx, span, target))
        }
    }
}

/// The field an entry of a pattern on a module names and the name it binds
/// it as. Every field is named and bound to a name: `name`, or
/// `name = other`; `name = name` written out is LUS2020 (`lang.md` 2.9), but
/// for the one entry of a pattern, `alone`, where `(name)` would be a
/// grouping.
fn module_entry<'r>(ctx: &Ctx<'_, 'r>, field: &FieldPat, alone: bool) -> Elab<'r, (Ident, Ident)> {
    let pat = ctx.pat(field.pat);
    let span = ctx
        .ast()
        .map_or_else(|| Span::empty(0), |ast| ast.pat_span(field.pat));
    match (field.name, pat) {
        (None, Pat::Name(name)) => Ok((name, name)),
        (Some(label), Pat::Name(name)) if label.sym == name.sym && !alone => {
            let text = ctx.text(name.sym).to_string();
            Err(entry_error(
                ctx,
                label.span.join(name.span),
                format!("`{text} = {text}` names the field twice: write `{text}`"),
                format!("write `{text}`"),
            ))
        }
        (Some(label), Pat::Name(name)) => Ok((label, name)),
        (Some(label), Pat::Wildcard) => {
            let text = ctx.text(label.sym).to_string();
            Err(entry_error(
                ctx,
                label.span.join(span),
                format!("`{text} = _` binds nothing: leave it out"),
                "leave it out".to_string(),
            ))
        }
        _ => Err(entry_error(
            ctx,
            span,
            "a field of a module is taken by its name: write `name` or `name = other`".to_string(),
            "write `name` or `name = other`".to_string(),
        )),
    }
}

/// LUS2020 at an entry of a pattern on a module.
fn entry_error<'r>(ctx: &Ctx<'_, 'r>, span: Span, message: String, rule: String) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_NOT_WRITTEN_AS_ASKED,
            ctx.loc_of_span(span),
            message,
        )
        .with_data("rule", Data::str(rule)),
    )
}
