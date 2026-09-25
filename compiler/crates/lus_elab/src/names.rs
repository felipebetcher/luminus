//! What a name of an expression reaches: a constructor of the
//! expected type, a local, a global, or an error.
//!
//! The five rules are tried in order. The constructor comes first, so that
//! `half(part)` where a `Fraction` is expected is the constructor and not the
//! definition of the prelude (`lang.md` 2.3).

use lus_core::ids::{CtorId, GlobalId, TypeConId};
use lus_core::value::Value;
use lus_diag::codes::{self};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, Ident};
use lus_syntax::intern::Symbol;

use crate::closest::closest;
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError, NotCheckedBecause};
use crate::items::ItemRef;
use crate::lookup::{Head, MemberError};
use crate::session::ModuleId;

/// What a name stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resolved {
    /// A local, by its place in the scope.
    Local(usize),
    /// A top-level definition, an `extern` or an `axiom`.
    Global(GlobalId),
    /// A constructor of the expected type (rule 1).
    Ctor(CtorId),
}

/// What the head of a path stands for: a module, or whatever a bare name
/// stands for.
pub enum PathHead {
    /// A module, whose `pub` item the name after the dot is.
    Module(ModuleId),
    /// A value.
    Value(Resolved),
}

/// The constructor of the expected type that a name reaches, if any (rule 1).
/// The expected type has to force to an inductive type with a constructor of
/// that name that is visible here.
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

/// What a name of an expression reaches. `expected` is the type the place asks
/// for in `check`, and `None` in `infer`.
pub fn resolve(ctx: &mut Ctx, name: Ident, expected: Option<&Value>) -> Elab<Resolved> {
    // 1. A constructor of the expected type.
    if let Some(expected) = expected
        && let Some(ctor) = constructor_of(ctx, expected, name.sym)?
    {
        return Ok(Resolved::Ctor(ctor));
    }
    // 2. The locals, the innermost first.
    if let Some(at) = ctx.lookup_local(name.sym) {
        return Ok(Resolved::Local(at));
    }
    // 3. The top level, after locals have been checked.
    let module = ctx.module();
    if let Some(item) = ctx.session().lookup(module, ctx.statement(), name.sym) {
        return global_of(ctx, item);
    }
    // 4. A constructor of some type whose constructors are visible here. In
    // `check` against a type that has constructors and not this one, the name
    // is a mismatch and no unknown name; anywhere else the expected type is
    // what would have told the types apart.
    let found: Vec<TypeConId> = ctx
        .types_with_ctor(name.sym)
        .iter()
        .filter(|(type_con, ctor)| ctx.ctor_is_visible(*type_con, *ctor))
        .map(|(type_con, _)| *type_con)
        .collect();
    if !found.is_empty() {
        if let Some(expected) = expected
            && matches!(ctx.force(expected)?, Value::TypeCon(..))
        {
            return Err(of_another_type(ctx, name, expected, &found));
        }
        return Err(ambiguous(ctx, name, &found));
    }
    // 5. Nothing.
    Err(unknown(ctx, name))
}

/// What the head of a path reaches. An alias of an `import` is a module here,
/// and only here.
pub fn resolve_head(ctx: &mut Ctx, name: Ident) -> Elab<PathHead> {
    if let Some(at) = ctx.lookup_local(name.sym) {
        return Ok(PathHead::Value(Resolved::Local(at)));
    }
    let module = ctx.module();
    match ctx.session().lookup_head(module, ctx.statement(), name.sym) {
        Some(Head::Module(target)) => Ok(PathHead::Module(target)),
        Some(Head::Item(item)) => Ok(PathHead::Value(global_of(ctx, item)?)),
        None => Err(unknown(ctx, name)),
    }
}

/// The module an expression of a path names, when it names one: an alias, or
/// a path whose head is the name of a root and no name in scope, such as
/// `std.vec` (`lang.md` 2.2). Anything else is a value, and `None`.
pub fn module_of(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<ModuleId>> {
    match ctx.expr(expr) {
        Expr::Name(name) => match resolve_head(ctx, name)? {
            PathHead::Module(target) => Ok(Some(target)),
            PathHead::Value(_) => Ok(None),
        },
        Expr::Path { .. } => {
            let mut parts = Vec::new();
            let mut at = expr;
            let head = loop {
                match ctx.expr(at) {
                    Expr::Path { base, field } => {
                        parts.push(field.sym);
                        at = base;
                    }
                    Expr::Name(name) => break name,
                    _ => return Ok(None),
                }
            };
            if ctx.lookup_local(head.sym).is_some()
                || ctx
                    .session()
                    .lookup(ctx.module(), ctx.statement(), head.sym)
                    .is_some()
            {
                return Ok(None);
            }
            let mut written = ctx.text(head.sym).to_string();
            for part in parts.iter().rev() {
                written.push('.');
                written.push_str(ctx.text(*part));
            }
            let Some(module) = ctx.session().module(ctx.module()) else {
                return Ok(None);
            };
            Ok(module
                .imports
                .iter()
                .find(|import| import.stmt.is_some() && import.module == written)
                .and_then(|import| import.target))
        }
        _ => Ok(None),
    }
}

/// The error of `.Name` where the type the place asks for has no constructor
/// of that name: LUS2001 when that type is known, and LUS2002 when nothing
/// says which type it is (`lang.md` 2.3).
pub fn no_constructor(ctx: &mut Ctx, name: Ident, expected: &Value) -> ElabError {
    let known = matches!(ctx.force(expected), Ok(Value::TypeCon(..)));
    let loc = ctx.loc_of_span(name.span);
    if !known {
        return ElabError::cannot_infer(loc, "a constructor takes its type from where it is used");
    }
    let text = ctx.text(name.sym).to_string();
    let names = ctx.names();
    let shown = ctx.show(expected, &names);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!("`.{text}` is no constructor of `{shown}`"),
        )
        .with_data("expected", Data::str(shown))
        .with_data("name", Data::str(text)),
    )
}

/// `module.name`: the `pub` item of that module.
pub fn member(ctx: &mut Ctx, target: ModuleId, field: Ident) -> Elab<Resolved> {
    match ctx.session().member(target, field.sym) {
        Ok(item) => global_of(ctx, item),
        Err(MemberError::Unknown { closest }) => {
            let text = ctx.text(field.sym).to_string();
            let module = ctx.session().name_of(target).to_string();
            let loc = ctx.loc_of_span(field.span);
            Err(not_found(loc, &text, &module, closest))
        }
        Err(MemberError::NotPub { item }) => {
            let text = ctx.text(field.sym).to_string();
            let module = ctx.session().name_of(target).to_string();
            let loc = ctx.loc_of_span(field.span);
            let mut diagnostic = Diagnostic::new(
                codes::NAME_NOT_PUB,
                loc,
                format!("`{text}` is not `pub` in `{module}`"),
            )
            .with_data("name", Data::str(text.clone()))
            .with_data("module", Data::str(module));
            if let Some(at) = item_loc(ctx, item) {
                diagnostic =
                    diagnostic.with_note(at, format!("`{text}` is defined here without `pub`"));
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

/// LUS1008: a bare name that only an `import` binds, which is a module and no
/// value.
pub fn module_as_value(ctx: &mut Ctx, name: Ident, target: ModuleId) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let module = ctx.session().name_of(target).to_string();
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = Diagnostic::new(
        codes::MODULE_USED_AS_VALUE,
        loc,
        format!("`{text}` is a module, not a value"),
    )
    .with_data("name", Data::str(text.clone()))
    .with_data("module", Data::str(module));
    if let Some(at) = import_loc(ctx, name.sym) {
        diagnostic = diagnostic.with_note(at, format!("the `import` that makes `{text}` a module"));
    }
    ElabError::of(diagnostic)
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

/// LUS2001: a constructor of another type where a value of this one belongs.
/// `add(zero, unit)` is a mismatch and no unknown name.
fn of_another_type(ctx: &mut Ctx, name: Ident, expected: &Value, types: &[TypeConId]) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let names = ctx.names();
    let expected = ctx.show(expected, &names);
    let owners = type_names(ctx, types);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!("`{text}` is no constructor of `{expected}`"),
        )
        .with_data("expected", Data::str(expected))
        .with_data("name", Data::str(text))
        .with_data(
            "types",
            Data::List(owners.into_iter().map(Data::Str).collect()),
        ),
    )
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

/// LUS2004: a name that is a constructor of one or more types in scope and
/// that no expected type tells apart.
///
/// With one type the name is not ambiguous between types; what is missing is
/// the type of the place. The message says that, and both forms say what to
/// write (`lang.md` 2.3).
fn ambiguous(ctx: &mut Ctx, name: Ident, types: &[TypeConId]) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let names = type_names(ctx, types);
    let message = match names.as_slice() {
        [only] => format!(
            "`{text}` is a constructor of `{only}`, and nothing here says which type is expected"
        ),
        _ => format!("`{text}` is a constructor of more than one type here"),
    };
    ElabError::of(
        Diagnostic::new(codes::AMBIGUOUS_CONSTRUCTOR, loc, message)
            .with_data("name", Data::str(text))
            .with_data(
                "types",
                Data::List(names.into_iter().map(Data::Str).collect()),
            )
            .with_note(
                loc,
                "declare the type of the binding, or give the argument by name",
            ),
    )
}

/// LUS1004 for a bare name, or LUS1008 when the name is only a module.
fn unknown(ctx: &mut Ctx, name: Ident) -> ElabError {
    if let Some(target) = alias_of(ctx, name.sym) {
        return module_as_value(ctx, name, target);
    }
    let text = ctx.text(name.sym).to_string();
    let module = ctx.session().name_of(ctx.module()).to_string();
    let loc = ctx.loc_of_span(name.span);
    let near = near_names(ctx, &text);
    not_found(loc, &text, &module, near)
}

/// LUS1004 with the near names, if there are any.
fn not_found(loc: Loc, text: &str, module: &str, near: Vec<String>) -> ElabError {
    let mut diagnostic = Diagnostic::new(
        codes::UNKNOWN_NAME,
        loc,
        format!("`{text}` is not a name in scope"),
    )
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

/// The module an alias of this file names, when the name is one.
fn alias_of(ctx: &Ctx, sym: Symbol) -> Option<ModuleId> {
    let module = ctx.session().module(ctx.module())?;
    module
        .imports
        .iter()
        .find(|import| import.alias == sym && import.stmt.is_some())
        .and_then(|import| import.target)
}

/// Where the `import` that binds an alias is written.
fn import_loc(ctx: &Ctx, sym: Symbol) -> Option<Loc> {
    let module = ctx.session().module(ctx.module())?;
    let import = module
        .imports
        .iter()
        .find(|import| import.alias == sym && import.stmt.is_some())?;
    let stmt = import.stmt?;
    Some(ctx.loc_of_span(module.ast.stmt_span(stmt)))
}

/// Where an item of any module writes its name.
fn item_loc(ctx: &Ctx, item: ItemRef) -> Option<Loc> {
    let module = ctx.session().module(item.module)?;
    let found = ctx.session().items(item.module).get(item.index as usize)?;
    Some(Loc::new(module.file, found.name.span))
}

/// The names that are worth offering for one that was not found: the locals,
/// the items of this file that are in scope, the names its imports bring in
/// bare, and the `pub` items of the modules it imports without saying so.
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
    for (name, _) in session.bare_imports(ctx.module()) {
        candidates.push(session.interner.get(name.sym).to_string());
    }
    if let Some(module) = session.module(ctx.module()) {
        for import in &module.imports {
            // The two silent imports are the ones with no statement.
            if import.stmt.is_some() {
                continue;
            }
            let Some(target) = import.target else {
                continue;
            };
            for item in session.items(target) {
                if item.is_pub {
                    candidates.push(session.interner.get(item.name.sym).to_string());
                }
            }
        }
    }
    candidates.sort();
    candidates.dedup();
    let borrowed: Vec<&str> = candidates.iter().map(String::as_str).collect();
    closest(text, &borrowed)
}
