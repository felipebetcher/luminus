//! The top level: every module in the order the module graph resolved them
//! in, every item in source order, and the errors of one run.
//!
//! Each item gives at most one error, the first one in it (`lang.md`
//! section 8). A definition that failed keeps its declared type, so the ones
//! that mention it are still checked; with no declared type it is absent, and
//! the ones that mention it are listed as not checked.

use std::collections::BTreeSet;

use lus_core::check::CheckInfo;
use lus_core::check::closed::Table;
use lus_core::check::recursion::{self, Unproved};
use lus_core::class::{Class4, Locals, class_of, fits};
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{PiClass, SortClass, Written};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{zonk, zonk_type_con};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, Mark, Stmt, StmtId};

use crate::ctx::{Ctx, Definition, Position, SourceExpr};
use crate::error::{Elab, ElabError, NotCheckedBecause};
use crate::expr::{check, infer};
use crate::function::{self, SelfAs};
use crate::items::ItemRef;
use crate::roles;
use crate::session::{ModuleId, ModuleState, Session};

/// One definition that was not checked, and why (`lang.md` section 8).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    /// The module the definition is in.
    pub module: ModuleId,
    /// Its name.
    pub name: String,
    /// What it mentions that was not checked.
    pub because: String,
}

/// One definition of the run, in the order the modules and the statements put
/// it. It is what `lus dump core` writes.
pub struct Defined {
    /// The item it comes from.
    pub item: ItemRef,
    /// The module it belongs to.
    pub module: ModuleId,
    /// Its name.
    pub name: Name,
    /// The global it declares.
    pub global: GlobalId,
}

/// What one module declared: the globals and the type formers it added, each
/// as the half-open range of ids the signature gave them.
///
/// A module comes after every module it imports, and ids are handed out in
/// order, so these ranges put the definitions of a run in the order the
/// passes over the core need: what is mentioned is declared before what
/// mentions it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The module.
    pub module: ModuleId,
    /// The first global it declared, and the one past its last.
    pub globals: (u32, u32),
    /// The first type former it declared, and the one past its last.
    pub type_cons: (u32, u32),
}

/// What one run of the elaborator leaves: the errors, what was not checked,
/// and everything the dump needs.
pub struct Elaboration<'s> {
    ctx: Ctx<'s>,
    diagnostics: Vec<Diagnostic>,
    not_checked: Vec<NotChecked>,
    pub(crate) definitions: Vec<Defined>,
    declared: Vec<Declared>,
    failed: BTreeSet<ItemRef>,
    check: CheckInfo,
    /// What never reduces, filled as `const` and the rule of closed
    /// computations ask (`lang.md` 2.15).
    closed: Table,
}

impl<'s> Elaboration<'s> {
    /// The errors of the run, in the order a run reports them.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The definitions that were not checked, in the order of the modules.
    pub fn not_checked(&self) -> &[NotChecked] {
        &self.not_checked
    }

    /// Every definition the run made, in the order of the modules and then of
    /// the statements. It is what the dump walks.
    pub fn definitions(&self) -> &[Defined] {
        &self.definitions
    }

    /// The context, with the terms and the top level the run built.
    pub fn ctx(&self) -> &Ctx<'s> {
        &self.ctx
    }

    /// The same, to write a dump: printing replaces the solved unknowns first.
    pub fn ctx_mut(&mut self) -> &mut Ctx<'s> {
        &mut self.ctx
    }

    /// What each module that was checked declared, in the order of the
    /// modules. It is what the passes over the core walk.
    pub fn declared(&self) -> &[Declared] {
        &self.declared
    }

    /// True when the item gave an error in phase 2, or mentions something that
    /// was not checked. The passes over the core leave it alone: one
    /// definition gives one error (`lang.md` section 8).
    pub fn failed(&self, item: ItemRef) -> bool {
        self.failed.contains(&item)
    }

    /// What the passes over the core inferred. It is empty until they run.
    pub fn check_info(&self) -> &CheckInfo {
        &self.check
    }

    /// The context and the table of the passes at once, which the driver of
    /// the passes writes into while it reads the terms.
    pub fn checking(&mut self) -> (&mut Ctx<'s>, &mut CheckInfo) {
        (&mut self.ctx, &mut self.check)
    }
}

/// Elaborates every module of a session that is checked.
pub fn elaborate(session: &Session) -> Elaboration<'_> {
    elaborate_with(session, |_| {})
}

/// The same, with a chance to fill the context first.
///
/// An item whose global the caller declares before the run keeps it, so this
/// is how something the source has no words for yet reaches a name: the run
/// still checks what the source says about the item and keeps the global that
/// is there.
pub fn elaborate_with(session: &Session, prepare: impl FnOnce(&mut Ctx)) -> Elaboration<'_> {
    let mut run = Elaboration {
        ctx: Ctx::new(session),
        diagnostics: Vec::new(),
        not_checked: Vec::new(),
        definitions: Vec::new(),
        declared: Vec::new(),
        failed: BTreeSet::new(),
        check: CheckInfo::default(),
        closed: Table::new(),
    };
    prepare(&mut run.ctx);
    for module in session.modules() {
        if module.state != ModuleState::Ok {
            continue;
        }
        let first_global = run.ctx.cx().signature().global_count();
        let first_type_con = run.ctx.cx().signature().type_con_count();
        module_items(&mut run, module.id);
        let last_global = run.ctx.cx().signature().global_count();
        let last_type_con = run.ctx.cx().signature().type_con_count();
        run.declared.push(Declared {
            module: module.id,
            globals: (first_global, last_global),
            type_cons: (first_type_con, last_type_con),
        });
    }
    universe_cycle(&mut run);
    // A `pub` signature names `pub` things, which only the whole run can say
    // (`lang.md` 2.9).
    let refused = crate::pub_signature::check(&run.ctx, &|item| run.failed.contains(&item));
    for (item, diagnostic) in refused {
        run.failed.insert(item);
        run.diagnostics.push(diagnostic);
    }
    let order = session.file_order();
    sort(&mut run.diagnostics, &order);
    run
}

/// Every item of one module, in source order.
fn module_items(run: &mut Elaboration, module: ModuleId) {
    run.ctx.set_module(module);
    let top = match run.ctx.session().module(module) {
        Some(found) => found.ast.top,
        None => return,
    };
    let stmts = run.ctx.stmt_list(top);
    for (at, stmt) in stmts.into_iter().enumerate() {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        run.ctx.set_statement(at);
        let Some(item) = item_of(run.ctx.session(), module, stmt) else {
            // A statement that phase 1 refused is no item, and it was
            // reported already.
            continue;
        };
        item_statement(run, item, stmt);
    }
}

/// One top-level statement that declares an item.
fn item_statement(run: &mut Elaboration, item: ItemRef, stmt: StmtId) {
    let (name, made) = match run.ctx.stmt(stmt) {
        Stmt::Extern { name, ty, .. } => (name, Made::Declared(ty, GlobalKind::Extern)),
        Stmt::Def {
            name,
            ty: Some(ty),
            value: None,
            ..
        } => (name, Made::Declared(ty, GlobalKind::Def)),
        Stmt::Def {
            name,
            ty,
            value: Some(value),
            ..
        } => (name, Made::Defined(ty, value)),
        _ => return,
    };
    let text = run.ctx.name(name.sym);
    let loc = run.ctx.loc_of_span(name.span);
    let global = run.ctx.global_of_item(item);
    run.ctx.begin_definition(Definition {
        item,
        sym: name.sym,
        name: text,
        loc,
        global,
    });
    let first_new_type = run.ctx.cx().signature().type_con_count();
    let outcome = match made {
        Made::Declared(ty, kind) => declare(&mut run.ctx, item, text, ty, kind)
            .and_then(|()| zonk_new_types(&mut run.ctx, first_new_type)),
        Made::Defined(ty, value) => {
            let attempt = Attempt {
                item,
                name: text,
                declared: ty,
                value,
                first_new_type,
            };
            define_until_it_ends(run, &attempt)
        }
    };
    if let Err(error) = outcome {
        failed(run, item, &error, loc);
    }
    // A definition that failed keeps its declared type, so it is in the dump
    // with no body. A forward declaration and its definition are one item and
    // one entry.
    if let Some(global) = run.ctx.global_of_item(item)
        && !run.definitions.iter().any(|defined| defined.item == item)
    {
        let module = run.ctx.module();
        run.definitions.push(Defined {
            item,
            module,
            name: text,
            global,
        });
    }
    run.ctx.end_definition();
}

/// What one definition is elaborated from, as many times as its recursions
/// ask (`lang.md` 2.14).
struct Attempt {
    item: ItemRef,
    name: Name,
    declared: Option<ExprId>,
    value: ExprId,
    first_new_type: u32,
}

/// `name [: T] = value;`, elaborated until every recursion in it is known to
/// end (`lang.md` 2.14, "How it ends").
///
/// The definition is elaborated with no fuel first, and the structural check
/// runs on what that made. Each `loop` that is not `unbounded`, and each
/// `function` calling itself by `self` or its label, that the check refuses
/// is then given a fuel the checker makes: the context goes back to where the
/// definition started and the definition is elaborated again, until the check
/// refuses nothing new. A recursion that no measure proves is LUS5005, and
/// the definition keeps the body it had with no fuel, so that what mentions
/// it is still checked against it.
fn define_until_it_ends(run: &mut Elaboration, attempt: &Attempt) -> Elab<()> {
    let mut fuelled: Vec<SourceExpr> = Vec::new();
    // Nothing of the definition is made yet, so going back here leaves no
    // trace of an attempt.
    let mut start = run.ctx.checkpoint();
    loop {
        run.ctx.set_fuelled(&fuelled);
        let outcome = define_once(run, attempt);
        let wanted = match &outcome {
            Ok(()) => unproved(&mut run.ctx, attempt, &fuelled),
            Err(ElabError::Plain(diagnostic))
                if !fuelled.is_empty() && diagnostic.code == codes::CANNOT_PROVE_THAT_IT_ENDS =>
            {
                let error = ElabError::Plain(diagnostic.clone());
                run.ctx.rewind(start);
                run.closed.clear();
                run.ctx.set_fuelled(&[]);
                // The elaboration with no fuel passed before, so it passes
                // again; the error is the one the fuel gave.
                define_once(run, attempt)?;
                return Err(error);
            }
            Err(_) => Vec::new(),
        };
        if wanted.is_empty() {
            run.ctx.set_fuelled(&[]);
            return outcome;
        }
        run.ctx.rewind(start);
        // What never reduces was asked of bodies that are gone.
        run.closed.clear();
        start = run.ctx.checkpoint();
        fuelled.extend(wanted);
    }
}

/// One elaboration of a definition, with the fuels the context holds.
fn define_once(run: &mut Elaboration, attempt: &Attempt) -> Elab<()> {
    define(
        &mut run.ctx,
        &mut run.closed,
        attempt.item,
        attempt.name,
        attempt.declared,
        attempt.value,
    )
    .and_then(|()| zonk_new_types(&mut run.ctx, attempt.first_new_type))
}

/// The recursions of a definition the structural check refuses and that have
/// no fuel yet, by the expression that writes each (`lang.md` 2.8 and 2.14).
/// A fault of the check is left to the passes over the core, which report it.
fn unproved(ctx: &mut Ctx, attempt: &Attempt, fuelled: &[SourceExpr]) -> Vec<SourceExpr> {
    // A fuel is built from `Nat`, `Lt`, `Acc` and `wf_nat` of the prelude
    // (`lang.md` 2.8). A run whose prelude has not got them makes none, and
    // the structural check reports what it refused.
    let builtins = ctx.cx().signature().builtins();
    let can_fuel = builtins.nat.is_some()
        && builtins.lt.is_some()
        && builtins.acc_type.is_some()
        && builtins.acc.is_some()
        && builtins.wf_nat.is_some();
    if !can_fuel {
        return Vec::new();
    }
    let Some(global) = ctx.global_of_item(attempt.item) else {
        return Vec::new();
    };
    let found = {
        let (cx, levels) = ctx.core_mut();
        recursion::unproved(cx, levels, &[global])
    };
    let Ok(found) = found else {
        return Vec::new();
    };
    let mut wanted = Vec::new();
    for one in found {
        let site = match one {
            Unproved::Global(_) => Some(ctx.written(attempt.value)),
            Unproved::Fix(term) => ctx
                .cx()
                .store()
                .origin(term)
                .and_then(|origin| ctx.written_at(origin)),
        };
        if let Some(site) = site
            && !fuelled.contains(&site)
            && !wanted.contains(&site)
        {
            wanted.push(site);
        }
    }
    wanted
}

/// LUS2017: a declaration writes bare `Type` where its class goes, as the
/// type it declares or as the result of the former it declares: a
/// declaration has no body to read the class off (`lang.md` 2.2).
fn bare_type(ctx: &Ctx, ty: ExprId) -> Elab<()> {
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let mut at = ty;
    for _ in 0..MAX_RESULTS {
        match *ast.expr(at) {
            Expr::Type => {
                let loc = ctx.expr_loc(at);
                return Err(ElabError::of(Diagnostic::new(
                    codes::DECLARATION_WRITES_BARE_TYPE,
                    loc,
                    "declare the class: `0 Type`, `1 Type` or `* Type`",
                )));
            }
            Expr::Function(id) => match ast.function(id).and_then(|data| data.result) {
                Some(result) => at = result,
                None => return Ok(()),
            },
            Expr::Marked {
                mark: Mark::Zero,
                inner,
            } if matches!(ast.expr(inner), Expr::Function(_)) => {
                at = inner;
            }
            _ => return Ok(()),
        }
    }
    Ok(())
}

/// How many results deep [`bare_type`] looks: a function type returning a
/// function type, and so on. The parser nests at most 256 levels.
const MAX_RESULTS: u32 = 512;

/// The class of a declared value, which decides what it is (`lang.md` 2.2):
/// a ghost constant for `0`, a symbol for `*`, and LUS2031 for `1`, a
/// resource from nothing. A declared type or function keeps its kind: its
/// class says whether it produces code.
fn value_kind(ctx: &mut Ctx, ty: TermId, kind: GlobalKind, loc: Loc) -> Elab<GlobalKind> {
    let value = ctx.eval(ty)?;
    if matches!(ctx.force(&value)?, Value::Sort(..) | Value::Pi(..)) {
        return Ok(kind);
    }
    match roles::class_here(ctx, &value)? {
        Class4::One => Err(value_of_class_one(ctx, &value, loc)),
        Class4::Zero | Class4::Many | Class4::Unknown => Ok(kind),
    }
}

/// LUS2031: a declared or top-level value of class `1` (`lang.md` 2.2).
fn value_of_class_one(ctx: &mut Ctx, ty: &Value, loc: Loc) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a top-level value of `{text}`, of class `1`, would be a fresh resource at each mention: write a function that gives it"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// Which of the two forms a statement is.
enum Made {
    /// `extern`, `axiom`, or a forward declaration: a type and no body.
    Declared(ExprId, GlobalKind),
    /// `name [: T] = value;`.
    Defined(Option<ExprId>, ExprId),
}

/// An item that failed: its error is reported, or it is listed as not
/// checked, and it is absent when it left no type behind.
fn failed(run: &mut Elaboration, item: ItemRef, error: &ElabError, loc: lus_diag::span::Loc) {
    if run.ctx.global_of_item(item).is_none() {
        run.ctx.set_absent(item);
    }
    // An item that failed has had its one error already, so the passes over
    // the core say nothing more about it (`lang.md` section 8).
    run.failed.insert(item);
    if let ElabError::NotChecked(because) = error {
        let name = item_name(run, item);
        // What is listed is the first name the definition mentions that has
        // no type (`lang.md` section 8).
        let because = match because {
            NotCheckedBecause::Item(other) => item_name(run, *other),
            NotCheckedBecause::Member { module, name } => format!(
                "{}.{}",
                run.ctx.session().name_of(*module),
                run.ctx.text(*name)
            ),
        };
        let module = run.ctx.module();
        run.not_checked.push(NotChecked {
            module,
            name,
            because,
        });
        return;
    }
    if let Some(diagnostic) = run.ctx.diagnostic(error, loc) {
        run.diagnostics.push(diagnostic);
    }
}

/// The name of an item as the source writes it.
fn item_name(run: &Elaboration, item: ItemRef) -> String {
    let session = run.ctx.session();
    session
        .items(item.module)
        .get(item.index as usize)
        .map(|found| session.interner.get(found.name.sym).to_string())
        .unwrap_or_default()
}

/// `extern name: T;`, `axiom name: T;` and a forward declaration: the type is
/// checked to be a type, and the global has no body.
fn declare(ctx: &mut Ctx, item: ItemRef, name: Name, ty: ExprId, kind: GlobalKind) -> Elab<()> {
    // A forward declaration is a `Def` with no body yet; an `extern` is not.
    let is_extern = kind != GlobalKind::Def;
    if is_extern {
        bare_type(ctx, ty)?;
    }
    let loc = ctx.expr_loc(ty);
    let ty = a_type(ctx, ty)?;
    // A type holds no `const` that runs, but one written there is still
    // refused or computed as it would be anywhere.
    crate::constant::settle(ctx, &mut Table::new())?;
    ctx.end_of_definition()?;
    check_classes(ctx)?;
    crate::constant::check_keys(ctx)?;
    let ty = zonked(ctx, ty)?;
    let kind = if is_extern {
        value_kind(ctx, ty, kind, loc)?
    } else {
        kind
    };
    let global = match ctx.global_of_item(item) {
        // A global the caller declared before the run keeps the type it was
        // given; the type the source writes is checked all the same.
        Some(global) => global,
        None => ctx.declare_item(item, name, ty, kind),
    };
    note_builtin(ctx, Builtin::Global(global));
    Ok(())
}

/// `name [: T] = value;`.
fn define(
    ctx: &mut Ctx,
    closed: &mut Table,
    item: ItemRef,
    name: Name,
    declared: Option<ExprId>,
    value: ExprId,
) -> Elab<()> {
    // A forward declaration gave the global its type already.
    let mut expected = match ctx.global_of_item(item) {
        Some(global) => Some(crate::expr::global_type(ctx, global)?),
        None => None,
    };
    if expected.is_none()
        && let Some(written) = declared
    {
        let (ty, ghost) = definition_type(ctx, written)?;
        let global = ctx.declare_item(item, name, ty, GlobalKind::Def);
        if ghost {
            ctx.cx_mut().signature_mut().set_ghost(global)?;
        }
        ctx.set_definition_global(global);
        expected = Some(crate::expr::global_type(ctx, global)?);
    }
    let (term, ty) = value_of_definition(ctx, value, expected.as_ref())?;
    // A `const` is run before the holes are decided: its unknown is one of
    // the definition's, and what it runs never reads a proof.
    let skipped = crate::constant::settle(ctx, closed)?;
    ctx.end_of_definition()?;
    check_classes(ctx)?;
    crate::constant::check_keys(ctx)?;
    let term = zonked(ctx, term)?;
    // A definition of class `0`, a `0 function` or a ghost constant among
    // them, has no runtime code, so nothing in it is a closed computation
    // (`lang.md` 2.15).
    let ghost = ctx
        .global_of_item(item)
        .is_some_and(|global| ctx.cx().signature().is_ghost(global));
    if !ghost && roles::class_here(ctx, &ty)? != Class4::Zero {
        crate::constant::closed_computations(ctx, closed, term, &skipped)?;
    }
    let global = match ctx.global_of_item(item) {
        Some(global) => global,
        None => {
            // A definition with no declared type takes the type of its value.
            let ty = ctx.quote(&ty)?;
            let ty = zonked(ctx, ty)?;
            let global = ctx.declare_item(item, name, ty, GlobalKind::Def);
            ctx.set_definition_global(global);
            global
        }
    };
    // A `type` that names itself set the body of its global already, since
    // the roles of its constructors read the class through it.
    let has_body = ctx
        .cx()
        .signature()
        .global(global)
        .is_some_and(|decl| decl.body.is_some());
    if !has_body {
        ctx.cx_mut().signature_mut().set_global_body(global, term)?;
    }
    zonk_global_ty(ctx, global)?;
    // Every mention of a top-level name is its value, so a value of class
    // `1` there would be a resource from nothing (`lang.md` 2.2).
    let ty = crate::expr::global_type(ctx, global)?;
    if roles::class_here(ctx, &ty)? == Class4::One {
        let loc = ctx.definition_loc();
        return Err(value_of_class_one(ctx, &ty, loc));
    }
    note_builtin(ctx, Builtin::Global(global));
    Ok(())
}

/// Checks by class every type the definition put where a sort with a class
/// is expected, an argument given to a binder of type `c Type` or any other
/// place, now that its holes are decided: `* Type` takes a type of class `*`,
/// `1 Type` one of class `1` or `*` or not known, `0 Type` one of class `0`
/// (`lang.md` 1.3). A `Ptr(T, static)` takes a `T` of class `*`
/// (`lang.md` 2.10). A mismatch is LUS2019.
fn check_classes(ctx: &mut Ctx) -> Elab<()> {
    let static_region = ctx.cx().signature().builtins().static_region;
    for check in ctx.take_class_checks() {
        // The argument may have been an unknown where it was noted; it is
        // read again with every solution written in, under the variables of
        // that scope.
        let depth = Lvl(u32::try_from(check.types.len()).unwrap_or(u32::MAX));
        let env = Env::empty().extend((0..depth.0).map(|level| Value::var(Lvl(level))));
        if let Some(region) = check.when_static {
            let region = zonk(ctx.cx_mut(), depth, region)?;
            let region = ctx.eval_in(&env, region)?;
            let is_static = matches!(
                ctx.force(&region)?,
                Value::Rigid(Head::Global(id), ref spine) if Some(id) == static_region && spine.is_empty()
            );
            if !is_static {
                continue;
            }
        }
        let term = zonk(ctx.cx_mut(), depth, check.arg)?;
        let arg = ctx.eval_in(&env, term)?;
        let class = class_of(ctx.cx(), Locals::Types(&check.types), &arg)?;
        if fits(class, check.sort) {
            continue;
        }
        let text = ctx.show(&arg, &check.names);
        let found = roles::class_text(class);
        let wanted = check.sort.as_str();
        let message = if check.when_static.is_some() {
            format!(
                "a static cell is shared by every mention, so `{text}` has to be of class `*`, and it is of class `{found}`"
            )
        } else {
            format!("`{text}` is of class `{found}`, and a type of `{wanted} Type` stands here")
        };
        return Err(ElabError::of(
            Diagnostic::new(codes::CLASS_ARGUMENT_DOES_NOT_FIT, check.loc, message)
                .with_data("argument", Data::str(text))
                .with_data("class", Data::str(found))
                .with_data("wanted", Data::str(wanted)),
        ));
    }
    Ok(())
}

/// Replaces every solved unknown in the declared type of a global. A hole in
/// a declared type (`x: Vec(_, n)`) is solved by the body, so a stored type
/// only holds what the definition settled.
fn zonk_global_ty(ctx: &mut Ctx, global: GlobalId) -> Elab<()> {
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return Ok(());
    };
    let zonked = zonked(ctx, ty)?;
    if zonked != ty {
        ctx.cx_mut().signature_mut().set_global_ty(global, zonked)?;
    }
    Ok(())
}

/// Replaces every solved unknown in what the type formers of this definition
/// store: their parameters and indices, and the fields and result indices of
/// each constructor. A field type that calls a function with an implicit
/// argument leaves a solved meta behind, and the checks that walk the stored
/// term afterward need it already solved.
///
/// Every type former the signature gained since the definition started is one
/// the definition declared, so a `type` inside a body is zonked as well.
fn zonk_new_types(ctx: &mut Ctx, first: u32) -> Elab<()> {
    let last = ctx.cx().signature().type_con_count();
    for index in first..last {
        zonk_type_con(ctx.cx_mut(), TypeConId::new(index))?;
    }
    Ok(())
}

/// The value of a definition is a statement, so an operator in it is bound in
/// front of it (`lang.md` 2.12). The declared type is not under that point:
/// it holds no statement, as `block.rs` leaves the declared type of a binding
/// outside.
///
/// With no declared type the type of the value is not known before the value
/// is elaborated, and a binding hoisted in front of it is written out with the
/// type of what follows it, so an unknown stands for that type and the value
/// settles it.
fn value_of_definition(
    ctx: &mut Ctx,
    value: ExprId,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let goal = match expected {
        Some(expected) => Some(expected.clone()),
        None if crate::hoist::has_operator(ctx, value) => {
            let origin = ctx.origin_of_expr(value);
            Some(ctx.fresh_type_meta(origin)?.1)
        }
        None => None,
    };
    let mut found: Option<Value> = None;
    let mut body = |ctx: &mut Ctx| {
        let (term, ty) = elaborate_value(ctx, value, expected)?;
        if expected.is_none()
            && let Some(goal) = &goal
        {
            let origin = ctx.origin_of_expr(value);
            ctx.unify(origin, &ty, goal)?;
        }
        found = Some(ty);
        Ok(term)
    };
    let term = crate::hoist::point(ctx, &[value], None, goal.as_ref(), &mut body)?;
    let Some(ty) = found else {
        return Err(ElabError::Core(lus_core::error::CoreError::BadId));
    };
    Ok((term, ty))
}

/// The value of a definition. A `function` that is the whole value takes the
/// definition itself as its self name.
fn elaborate_value(
    ctx: &mut Ctx,
    value: ExprId,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let function = match ctx.expr(value) {
        Expr::Function(id) => Some((id, PiClass::Computed)),
        Expr::Marked {
            mark: Mark::Zero,
            inner,
        } => match ctx.expr(inner) {
            Expr::Function(id) => Some((id, PiClass::Zero)),
            _ => None,
        },
        _ => None,
    };
    if let Some((id, class)) = function {
        let (term, ty) =
            function::infer_function_of_class(ctx, value, id, SelfAs::Definition, class)?;
        if let Some(expected) = expected {
            let origin = ctx.origin_of_expr(value);
            ctx.unify(origin, &ty, expected)?;
        }
        return Ok((term, ty));
    }
    match expected {
        Some(expected) => {
            let term = check(ctx, value, expected)?;
            Ok((term, expected.clone()))
        }
        None => infer(ctx, value),
    }
}

/// The declared type of a top-level definition, and whether it is written
/// `0` (`lang.md` 1.2): `1` makes a value of class `1`, which the top level
/// has none of (LUS2031, `lang.md` 2.2), and `0` makes a ghost constant,
/// erased, with no place in code.
fn definition_type(ctx: &mut Ctx, written: ExprId) -> Elab<(TermId, bool)> {
    let (ty, mark) = function::binding_type(ctx, written)?;
    match mark {
        Written::None => Ok((ty, false)),
        Written::Once => {
            let value = ctx.eval(ty)?;
            let loc = ctx.definition_loc();
            Err(value_of_class_one(ctx, &value, loc))
        }
        Written::Ghost => Ok((ty, true)),
    }
}

/// An expression that has to be a type: its own type is `Type` at a level of
/// its own.
fn a_type(ctx: &mut Ctx, ty: ExprId) -> Elab<TermId> {
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let made = check(ctx, ty, &Value::Sort(level, SortClass::Any));
    ctx.set_position(was);
    made
}

/// A term with every solved unknown replaced by its solution.
fn zonked(ctx: &mut Ctx, term: TermId) -> Elab<TermId> {
    let depth = ctx.depth();
    Ok(zonk(ctx.cx_mut(), depth, term)?)
}

/// What the checker knows by name (`lang.md` 2.11).
pub enum Builtin {
    /// A definition, an `extern` or an `axiom`.
    Global(GlobalId),
    /// An inductive type.
    Type(TypeConId),
    /// A constructor.
    Ctor(CtorId),
}

/// Fills `Builtins` when the definition being elaborated is one of the names
/// the checker knows, in `std.prelude`, `std.machine`, `std.effects` or
/// `std.memory` and in no other module.
pub fn note_builtin(ctx: &mut Ctx, what: Builtin) {
    let Some(definition) = ctx.definition().copied() else {
        return;
    };
    let module = ctx.session().name_of(ctx.module()).to_string();
    let name = ctx.text(definition.sym).to_string();
    let global = match what {
        Builtin::Global(id) => Some(id),
        _ => None,
    };
    let builtins = ctx.cx_mut().signature_mut().builtins_mut();
    match (module.as_str(), name.as_str(), what) {
        ("std.prelude", "Nat", Builtin::Type(id)) => builtins.nat = Some(id),
        ("std.prelude", "add", Builtin::Global(id)) => builtins.add = Some(id),
        ("std.prelude", "sub", Builtin::Global(id)) => builtins.sub = Some(id),
        ("std.prelude", "half", Builtin::Global(id)) => builtins.half = Some(id),
        // The goal forms a hole may be decided against.
        ("std.prelude", "Le", Builtin::Type(id)) => builtins.le = Some(id),
        ("std.prelude", "Lt", Builtin::Global(id)) => builtins.lt = Some(id),
        ("std.prelude", "Eq", Builtin::Type(id)) => builtins.eq = Some(id),
        // The lemmas a decided equality is written with (`lang.md` 3.2), and
        // the transport a decided cast is written with (`lang.md` 3.4).
        ("std.prelude", "sym", Builtin::Global(id)) => builtins.sym = Some(id),
        ("std.prelude", "trans", Builtin::Global(id)) => builtins.trans = Some(id),
        ("std.prelude", "cong", Builtin::Global(id)) => builtins.cong = Some(id),
        ("std.prelude", "cast", Builtin::Global(id)) => builtins.cast = Some(id),
        ("std.prelude", "Not", Builtin::Global(id)) => builtins.not = Some(id),
        ("std.prelude", "Lex", Builtin::Type(id)) => builtins.lex = Some(id),
        ("std.prelude", "NoSize", Builtin::Global(id)) => builtins.no_size = Some(id),
        // What the fuel the checker makes is built from (`lang.md` 2.8 and
        // 2.14).
        ("std.prelude", "Acc", Builtin::Type(id)) => builtins.acc_type = Some(id),
        ("std.prelude", "wf_nat", Builtin::Global(id)) => builtins.wf_nat = Some(id),
        ("std.prelude", "wf_lex", Builtin::Global(id)) => builtins.wf_lex = Some(id),
        ("std.machine", "u64", Builtin::Global(id)) => builtins.u64_type = Some(id),
        ("std.machine", "nat", Builtin::Global(id)) => builtins.nat_of_u64 = Some(id),
        ("std.machine", "nat_inj", Builtin::Global(id)) => builtins.nat_inj = Some(id),
        // What the five operators are sugar for (`lang.md` 2.12).
        ("std.machine", "add_u64", Builtin::Global(id)) => builtins.add_u64 = Some(id),
        ("std.machine", "sub_u64", Builtin::Global(id)) => builtins.sub_u64 = Some(id),
        ("std.machine", "half_u64", Builtin::Global(id)) => builtins.half_u64 = Some(id),
        ("std.machine", "lt_u64", Builtin::Global(id)) => builtins.lt_u64 = Some(id),
        ("std.machine", "eq_u64", Builtin::Global(id)) => builtins.eq_u64 = Some(id),
        // The two externs that reduce on literals and no operator stands for
        // (`lang.md` 2.15).
        ("std.machine", "succ_u64", Builtin::Global(id)) => builtins.succ_u64 = Some(id),
        ("std.machine", "add_u64_checked", Builtin::Global(id)) => {
            builtins.add_u64_checked = Some(id);
        }
        // The type of a string literal (`lang.md` 2.11).
        ("std.effects", "Str", Builtin::Global(id)) => builtins.str_type = Some(id),
        // The token `main` takes and gives back (`lang.md` 5).
        ("std.effects", "Host", Builtin::Global(id)) => builtins.host = Some(id),
        // The type of what gives no value.
        ("std.prelude", "Unit", Builtin::Type(id)) => builtins.unit = Some(id),
        // A record in memory is its fields in memory, and these are the two
        // names the checker knows that by (`lang.md` 2.10).
        ("std.memory", "Ptr", Builtin::Global(id)) => builtins.ptr = Some(id),
        // The region whose pointers are copyable (`lang.md` 2.10).
        ("std.memory", "static", Builtin::Global(id)) => builtins.static_region = Some(id),
        ("std.memory", "heap", Builtin::Global(id)) => builtins.heap = Some(id),
        ("std.memory", "stack", Builtin::Global(id)) => builtins.stack = Some(id),
        ("std.memory", "array_len", Builtin::Global(id)) => builtins.array_len = Some(id),
        // The content of a cell and of an array (`lang.md` 2.10).
        ("std.prelude", "Cell", Builtin::Type(id)) => builtins.cell = Some(id),
        ("std.prelude", "cells", Builtin::Global(id)) => builtins.cells = Some(id),
        ("std.prelude", "Place", Builtin::Global(id)) => builtins.place = Some(id),
        // What `[a, b]` and `[e; n]` are in an erased position, and the
        // functions over the content of an array (`lang.md` 2.10).
        ("std.prelude", "List", Builtin::Type(id)) => builtins.list = Some(id),
        ("std.prelude", "cell_at", Builtin::Global(id)) => builtins.cell_at = Some(id),
        ("std.prelude", "update", Builtin::Global(id)) => builtins.update = Some(id),
        ("std.prelude", "take", Builtin::Global(id)) => builtins.take = Some(id),
        ("std.prelude", "drop", Builtin::Global(id)) => builtins.drop = Some(id),
        ("std.prelude", "append", Builtin::Global(id)) => builtins.append = Some(id),
        ("std.prelude", "replicate", Builtin::Global(id)) => builtins.replicate = Some(id),
        ("std.prelude", "set_nth", Builtin::Global(id)) => builtins.set_nth = Some(id),
        ("std.prelude", "length", Builtin::Global(id)) => builtins.length = Some(id),
        ("std.memory", "CellPerm", Builtin::Global(id)) => builtins.cell_perm = Some(id),
        ("std.memory", "CellState", Builtin::Type(id)) => builtins.cell_state = Some(id),
        ("std.memory", "ArrayPerm", Builtin::Global(id)) => builtins.array_perm = Some(id),
        // The decision a split on an index is a `match` on, and the lemmas
        // the steps of the contents are (`lang.md` 3.1).
        ("std.prelude", "eq_nat", Builtin::Global(id)) => builtins.eq_nat = Some(id),
        ("std.prelude", "cell_at_update_same", Builtin::Global(id)) => {
            builtins.cell_at_update_same = Some(id);
        }
        ("std.prelude", "cell_at_update_other", Builtin::Global(id)) => {
            builtins.cell_at_update_other = Some(id);
        }
        ("std.prelude", "cell_at_append_left", Builtin::Global(id)) => {
            builtins.cell_at_append_left = Some(id);
        }
        ("std.prelude", "cell_at_append_right", Builtin::Global(id)) => {
            builtins.cell_at_append_right = Some(id);
        }
        ("std.prelude", "cell_at_replicate", Builtin::Global(id)) => {
            builtins.cell_at_replicate = Some(id);
        }
        ("std.prelude", "cell_at_cells", Builtin::Global(id)) => builtins.cell_at_cells = Some(id),
        ("std.prelude", "cell_at_take", Builtin::Global(id)) => builtins.cell_at_take = Some(id),
        ("std.prelude", "cell_at_drop", Builtin::Global(id)) => builtins.cell_at_drop = Some(id),
        ("std.prelude", "length_update", Builtin::Global(id)) => builtins.length_update = Some(id),
        ("std.prelude", "length_append", Builtin::Global(id)) => builtins.length_append = Some(id),
        ("std.prelude", "length_take", Builtin::Global(id)) => builtins.length_take = Some(id),
        ("std.prelude", "length_drop", Builtin::Global(id)) => builtins.length_drop = Some(id),
        ("std.prelude", "length_cells", Builtin::Global(id)) => builtins.length_cells = Some(id),
        ("std.prelude", "length_replicate", Builtin::Global(id)) => {
            builtins.length_replicate = Some(id);
        }
        ("std.prelude", "length_set_nth", Builtin::Global(id)) => {
            builtins.length_set_nth = Some(id);
        }
        ("std.prelude", "set_nth_append", Builtin::Global(id)) => {
            builtins.set_nth_append = Some(id);
        }
        _ => {}
    }
    if module == "std.machine"
        && let Some(id) = global
    {
        // A failure here leaves the proofs unset, and then the rules that
        // need them do not fire: the call stays stuck, as with no equation.
        let _ = note_equations(ctx, &name, id);
    }
}

/// The decided holes the equations of `lang.md` 2.15 give their proofs by:
/// for `lt_u64` the proposition of its `Dec` and its negation, for `eq_u64`
/// the negation, for `add_u64_checked` the refutation its `.Error` carries.
/// Each goal is the extern's own parameters over that part of its result
/// type, so it is read off the declaration and never written twice.
fn note_equations(ctx: &mut Ctx, name: &str, id: GlobalId) -> Elab<()> {
    use lus_core::term::{DecidedData, Range, Term};
    let not = ctx.cx().signature().builtins().not;
    let Some(ty) = ctx.cx().signature().global(id).map(|decl| decl.ty) else {
        return Ok(());
    };
    let Some(Term::Pi(telescope, result, _)) = ctx.cx().store().term(ty) else {
        return Ok(());
    };
    let Some(Term::App(_, parts)) = ctx.cx().store().term(result) else {
        return Ok(());
    };
    let parts = ctx.cx().store().terms(parts).to_vec();
    let origin = lus_core::ids::Origin::CHECKER;
    let negated = |ctx: &mut Ctx, body: TermId| -> Option<TermId> {
        let not = not?;
        let store = ctx.cx_mut().store_mut();
        let head = store.add(Term::Global(not), origin);
        let args = store.add_terms(&[body]);
        Some(store.add(Term::App(head, args), origin))
    };
    let decided = |ctx: &mut Ctx, goal: TermId| {
        ctx.cx_mut().store_mut().add_decided(DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        })
    };
    let pi = |ctx: &mut Ctx, body: TermId| {
        ctx.cx_mut()
            .store_mut()
            .add(Term::Pi(telescope, body, PiClass::Computed), origin)
    };
    match (name, parts.as_slice()) {
        ("lt_u64", [proposition]) => {
            let held = pi(ctx, *proposition);
            let yes = decided(ctx, held);
            let no = match negated(ctx, *proposition) {
                Some(body) => {
                    let refuted = pi(ctx, body);
                    Some(decided(ctx, refuted))
                }
                None => None,
            };
            let equations = &mut ctx.cx_mut().signature_mut().builtins_mut().equations;
            equations.lt_yes = Some(yes);
            equations.lt_no = no;
        }
        ("eq_u64", [proposition]) => {
            if let Some(body) = negated(ctx, *proposition) {
                let refuted = pi(ctx, body);
                let no = decided(ctx, refuted);
                ctx.cx_mut().signature_mut().builtins_mut().equations.eq_no = Some(no);
            }
        }
        ("add_u64_checked", [_, reason]) => {
            let refuted = pi(ctx, *reason);
            let no_room = decided(ctx, refuted);
            ctx.cx_mut()
                .signature_mut()
                .builtins_mut()
                .equations
                .no_room = Some(no_room);
        }
        _ => {}
    }
    Ok(())
}

/// The item a top-level statement declares, when phase 1 kept it.
fn item_of(session: &Session, module: ModuleId, stmt: StmtId) -> Option<ItemRef> {
    let index = session
        .items(module)
        .iter()
        .position(|item| item.definition == stmt || item.declaration == Some(stmt))?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).unwrap_or(u32::MAX),
    })
}

/// LUS2006: the universe levels of the run go around a cycle (`lang.md` 1.4).
fn universe_cycle(run: &mut Elaboration) {
    let Err(cycle) = run.ctx.levels().check() else {
        return;
    };
    let Some(first) = cycle.edges().first().copied() else {
        return;
    };
    let mut names: Vec<String> = Vec::new();
    let mut notes: Vec<(lus_diag::span::Loc, String)> = Vec::new();
    for edge in cycle.edges() {
        let name = match run.ctx.definition_of_origin(edge.origin) {
            Some(definition) => run.ctx.text(definition.sym).to_string(),
            None => String::new(),
        };
        let loc = run.ctx.loc(edge.origin);
        let step = if edge.strict {
            format!("`{name}` needs a level above this one")
        } else {
            format!("`{name}` needs a level at least this high")
        };
        if !name.is_empty() && !names.contains(&name) {
            names.push(name);
        }
        notes.push((loc, step));
    }
    let loc = run.ctx.loc(first.origin);
    let mut diagnostic = Diagnostic::new(
        codes::UNIVERSE_CYCLE,
        loc,
        "the universe levels of these definitions need each other around a cycle",
    )
    .with_data(
        "definitions",
        Data::List(names.into_iter().map(Data::Str).collect()),
    );
    for (at, message) in notes {
        diagnostic = diagnostic.with_note(at, message);
    }
    run.diagnostics.push(diagnostic);
}
