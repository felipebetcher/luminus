//! What a name of an expression reaches: a local, a global, or an error; and
//! what a constructor `.name` reaches in the type its place gives.
//!
//! A bare name is never a constructor (`lang.md` 2.3): the locals are tried
//! first, then the top level, then the roots, which are no value. A
//! constructor is written `.name` and is looked up in the expected or matched
//! type only, with no look-through.

use lus_core::ids::{CtorId, GlobalId, TypeConId};
use lus_core::value::Value;
use lus_diag::codes::{self};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{ExprId, FieldPat, Ident, Pat, PatId};
use lus_syntax::intern::Symbol;

use crate::closest::closest;
use crate::ctx::{Ctx, FromModule, LocalKind};
use crate::error::{Elab, ElabError, NotCheckedBecause};
use crate::items::ItemRef;
use crate::lookup::{Head, MemberError, Scoped, module_of_path};
use crate::session::ModuleId;

/// What a name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resolved {
    /// A local, by its place in the scope.
    Local(usize),
    /// A top-level definition, an `extern` or an `axiom`.
    Global(GlobalId),
}

/// What the head of a path stands for: a module, or whatever a bare name
/// stands for.
pub enum PathHead {
    /// A module, whose `pub` item the name after the dot is.
    Module(ModuleId),
    /// A value.
    Value(Resolved),
}

/// The constructor `.name` reaches in the type its place gives, if any. The
/// type has to force to an inductive type with a constructor of that name that
/// is visible here (`lang.md` 2.3).
pub fn constructor_of(ctx: &mut Ctx, expected: &Value, sym: Symbol) -> Elab<Option<CtorId>> {
    let forced = ctx.force(expected)?;
    let Value::TypeCon(type_con, _) = forced else {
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

/// What a name of an expression reaches: a local, then a name of the top
/// level. A bare name is never a constructor (`lang.md` 2.3).
pub fn resolve(ctx: &mut Ctx, name: Ident) -> Elab<Resolved> {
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
fn root_as_value(ctx: &Ctx, name: Ident) -> ElabError {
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
fn local_module_name(ctx: &Ctx, at: usize) -> Option<FromModule> {
    match ctx.local(at)?.kind {
        LocalKind::FromModule(target) => Some(target),
        _ => None,
    }
}

/// What the head of a path reaches: a module, or whatever a bare name
/// reaches.
pub fn resolve_head(ctx: &mut Ctx, name: Ident) -> Elab<PathHead> {
    if let Some(at) = ctx.lookup_local(name.sym) {
        return Ok(match local_module_name(ctx, at) {
            Some(FromModule::Module(target)) => PathHead::Module(target),
            Some(FromModule::Global(global)) => PathHead::Value(Resolved::Global(global)),
            None => PathHead::Value(Resolved::Local(at)),
        });
    }
    let module = ctx.module();
    match ctx.session().lookup(module, ctx.statement(), name.sym) {
        Some(Head::Module(target)) => Ok(PathHead::Module(target)),
        Some(Head::Item(item)) => Ok(PathHead::Value(global_of(ctx, item)?)),
        None => Err(unknown(ctx, name)),
    }
}

/// The module an expression names, when it names one: a name bound to a
/// module, a path from a root that nothing in scope hides, such as `std.vec`,
/// or a field of a module that is itself a module (`lang.md` 2.9). Anything
/// else is a value, and `None`.
pub fn module_of(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<ModuleId>> {
    let Some(ast) = ctx.ast() else {
        return Ok(None);
    };
    let session = ctx.session();
    let module = ctx.module();
    let at = ctx.statement();
    let locals = &*ctx;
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
    Ok(module_of_path(session, module, ast, expr, &mut scoped))
}

/// LUS1010: a module where a type is asked. A module has no type that can be
/// written, so it stands only where no type is asked: the right side of a
/// definition, the head of a path, the right side of a pattern (`lang.md`
/// 2.9).
pub fn module_has_no_type(ctx: &Ctx, span: Span, target: ModuleId) -> ElabError {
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
pub fn no_constructor(ctx: &mut Ctx, name: Ident, expected: &Value) -> ElabError {
    let forced = match ctx.force(expected) {
        Ok(forced) => forced,
        Err(error) => return error,
    };
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let names = ctx.names();
    let shown = ctx.show(&forced, &names);
    let (message, ctors) = match &forced {
        Value::TypeCon(type_con, _) => {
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

/// The names of the constructors of a type that are visible here, in the
/// order of the declaration.
pub fn visible_ctors(ctx: &Ctx, type_con: TypeConId) -> Vec<String> {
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
pub fn nothing_gives_its_type(ctx: &mut Ctx, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let found: Vec<TypeConId> = ctx
        .types_with_ctor(name.sym)
        .iter()
        .filter(|(type_con, ctor)| ctx.ctor_is_visible(*type_con, *ctor))
        .map(|(type_con, _)| *type_con)
        .collect();
    let owners = type_names(ctx, &found);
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

/// `module.name`: the `pub` name of that module, which is a field of it
/// (`lang.md` 2.9).
pub fn member(ctx: &mut Ctx, target: ModuleId, field: Ident) -> Elab<Resolved> {
    match ctx.session().member(target, field.sym) {
        Ok(Head::Item(item)) => global_of(ctx, item),
        Ok(Head::Module(module)) => Err(module_has_no_type(ctx, field.span, module)),
        Err(MemberError::Unknown { closest }) => {
            let text = ctx.text(field.sym).to_string();
            let session = ctx.session();
            let message = format!("`{}` has no `{text}`", session.short_name(target));
            let module = session.name_of(target).to_string();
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
                format!("`{text}` is not `pub` in `{owner}`"),
            )
            .with_data("name", Data::str(text.clone()))
            .with_data("module", Data::str(owner));
            if let Some(file) = ctx.session().module(module).map(|found| found.file) {
                diagnostic = diagnostic.with_note(
                    Loc::new(file, span),
                    format!("`{text}` is defined here without `pub`"),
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
fn global_of(ctx: &mut Ctx, item: ItemRef) -> Elab<Resolved> {
    match ctx.global_of_item(item) {
        Some(global) => Ok(Resolved::Global(global)),
        None => Err(ElabError::NotChecked(NotCheckedBecause::Item(item))),
    }
}

/// The names of the types that have a constructor, without repeats.
fn type_names(ctx: &Ctx, types: &[TypeConId]) -> Vec<String> {
    let mut names: Vec<String> = types
        .iter()
        .filter_map(|type_con| ctx.cx().signature().type_con(*type_con))
        .map(|decl| ctx.text_of(decl.name))
        .collect();
    names.dedup();
    names
}

/// LUS1004 for a bare name.
fn unknown(ctx: &mut Ctx, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let module = ctx.session().name_of(ctx.module()).to_string();
    let loc = ctx.loc_of_span(name.span);
    let near = near_names(ctx, &text);
    let message = format!("`{text}` is not a name in scope");
    not_found(loc, message, &text, &module, near)
}

/// LUS1004 with the near names, if there are any.
fn not_found(loc: Loc, message: String, text: &str, module: &str, near: Vec<String>) -> ElabError {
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
/// the names of this file that are in scope, and the `pub` names of the
/// prelude and of the machine module.
fn near_names(ctx: &Ctx, text: &str) -> Vec<String> {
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
pub fn bind_module(ctx: &mut Ctx, pat: PatId, value: ExprId, target: ModuleId) -> Elab<()> {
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
fn module_entry(ctx: &Ctx, field: &FieldPat, alone: bool) -> Elab<(Ident, Ident)> {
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
fn entry_error(ctx: &Ctx, span: Span, message: String, rule: String) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_NOT_WRITTEN_AS_ASKED,
            ctx.loc_of_span(span),
            message,
        )
        .with_data("rule", Data::str(rule)),
    )
}
