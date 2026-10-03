//! The top level: every module in the order the module graph resolved them
//! in, every item in source order, and the errors of one run.
//!
//! Each item gives at most one error, the first one in it (`lang.md`
//! section 8). A definition that failed keeps its declared type, so the ones
//! that mention it are still checked; with no declared type it is absent, and
//! the ones that mention it are listed as not checked.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::CheckInfo;
use lus_core::check::action::fill_actions;
use lus_core::check::closed::Table;
use lus_core::check::recursion::{self, Unproved};
use lus_core::class::{Class4, Locals};
use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{PiClass, SortClass, Term, Unfold, Written};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk, zonk_type_con};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, Mark, Stmt, StmtId};
use lus_syntax::intern::Symbol;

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

/// The recursions the checker gave a fuel it made, statement by statement,
/// each by the expression that writes it (`lang.md` 2.14). The same sources
/// name the same expressions, so a run of them may start from what another
/// run found.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Fuels(BTreeMap<ItemRef, Vec<SourceExpr>>);

impl Fuels {
    /// How many recursions were given a fuel.
    pub fn len(&self) -> usize {
        self.0.values().map(Vec::len).sum()
    }

    /// True when no recursion was given a fuel.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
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
    /// The fuels each statement starts its first attempt with.
    given: Fuels,
    /// The fuels each statement ended with.
    fuels: Fuels,
    /// How many times a statement was taken back to be elaborated again.
    rewinds: u32,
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

    /// The recursions the run gave a fuel it made.
    pub fn fuels(&self) -> &Fuels {
        &self.fuels
    }

    /// How many times a statement was taken back to where it started and
    /// elaborated again with more fuels (`lang.md` 2.14).
    pub fn rewinds(&self) -> u32 {
        self.rewinds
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
    elaborate_all(session, Fuels::default(), prepare)
}

/// Elaborates every module of a session, each statement starting from the
/// fuels another run of the same sources found for it. A run that finds no
/// more has nothing to take back, and makes what a run that took its
/// attempts back made.
pub fn elaborate_from<'s>(session: &'s Session, fuels: &Fuels) -> Elaboration<'s> {
    elaborate_all(session, fuels.clone(), |_| {})
}

/// The run itself.
fn elaborate_all(
    session: &Session,
    given: Fuels,
    prepare: impl FnOnce(&mut Ctx),
) -> Elaboration<'_> {
    let mut run = Elaboration {
        ctx: Ctx::new(session),
        diagnostics: Vec::new(),
        not_checked: Vec::new(),
        definitions: Vec::new(),
        declared: Vec::new(),
        failed: BTreeSet::new(),
        check: CheckInfo::default(),
        closed: Table::new(),
        given,
        fuels: Fuels::default(),
        rewinds: 0,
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
    let attempt = Attempt {
        item,
        name: text,
        sym: name.sym,
        made,
        first_new_type,
    };
    let outcome = until_it_ends(run, &attempt);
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

/// What one statement is elaborated from, as many times as its recursions
/// ask (`lang.md` 2.14).
struct Attempt {
    item: ItemRef,
    name: Name,
    /// The name as the source writes it.
    sym: Symbol,
    made: Made,
    first_new_type: u32,
}

/// One statement, elaborated until every recursion in it is known to end
/// (`lang.md` 2.14, "How it ends"). A declared type is read by the checker as
/// a body is, so an `extern` or a forward declaration goes through this too
/// (`lang.md` 2.8).
///
/// The statement is elaborated with no fuel first, and the structural check
/// runs on what that made. Each `loop` that is not `unbounded`, and each
/// `function` calling itself by `self`, its label or its forward-declared
/// name, that the check refuses is then given a fuel the checker makes: the
/// context goes back to where the statement started and the statement is
/// elaborated again, until the check refuses nothing new.
///
/// A recursion that no measure proves is LUS5005, and the statement fails as
/// any other does (`lang.md` section 8): it keeps the type it declared, with
/// no body, so that it never unfolds. A type that the failure left unfinished
/// is no type, and the statement is then absent.
fn until_it_ends(run: &mut Elaboration, attempt: &Attempt) -> Elab<()> {
    let mut fuelled = run.given.0.get(&attempt.item).cloned().unwrap_or_default();
    let outcome = attempts(run, attempt, &mut fuelled);
    run.ctx.set_fuelled(&[]);
    if !fuelled.is_empty() {
        run.fuels.0.insert(attempt.item, fuelled);
    }
    outcome
}

/// The attempts at one statement, from the fuels it starts with. `fuelled`
/// ends as the fuels of the last one.
fn attempts(run: &mut Elaboration, attempt: &Attempt, fuelled: &mut Vec<SourceExpr>) -> Elab<()> {
    // Nothing of the statement is made yet, so going back here leaves no
    // trace of an attempt.
    let mut start = run.ctx.checkpoint();
    loop {
        run.ctx.set_fuelled(fuelled);
        let first_term = run.ctx.cx().store().term_count();
        let outcome = once(run, attempt);
        let wanted = match &outcome {
            Ok(()) => unproved(&mut run.ctx, attempt, fuelled),
            Err(ElabError::Plain(diagnostic))
                if diagnostic.code == codes::CANNOT_PROVE_THAT_IT_ENDS =>
            {
                if !keeps_its_type(&mut run.ctx, attempt.item) {
                    run.ctx.rewind(start);
                    run.closed.clear();
                }
                return outcome;
            }
            // A recursion that never ends, unfolded by a conversion before
            // the statement was done, is what runs into a limit of the
            // checker. It owes a fuel as it would at the end.
            Err(error) if hit_a_limit(error) => made_unproved(&mut run.ctx, first_term, fuelled),
            Err(_) => Vec::new(),
        };
        if wanted.is_empty() {
            return outcome;
        }
        run.ctx.rewind(start);
        run.rewinds = run.rewinds.saturating_add(1);
        // What never reduces was asked of bodies that are gone.
        run.closed.clear();
        start = run.ctx.checkpoint();
        fuelled.extend(wanted);
    }
}

/// One elaboration of a statement, with the fuels the context holds.
fn once(run: &mut Elaboration, attempt: &Attempt) -> Elab<()> {
    let made = match attempt.made {
        Made::Declared(ty, kind) => declare(&mut run.ctx, attempt.item, attempt.name, ty, kind),
        Made::Defined(declared, value) => {
            define(&mut run.ctx, &mut run.closed, attempt, declared, value)
        }
    };
    made.and_then(|()| zonk_new_types(&mut run.ctx, attempt.first_new_type))?;
    actions_of(run, attempt.item)
}

/// Says whether the definition an item made is an action, by its type or by
/// what its body runs (rule 6 of `lang.md` 1.3). Evaluation never unfolds an
/// action, and a call of one is bound in front of its statement, so every
/// definition elaborated after this one has to know. A definition of a cycle
/// of forward declarations is asked alone here, with the others as they
/// stand; the passes over the core ask the cycle as a whole.
fn actions_of(run: &mut Elaboration, item: ItemRef) -> Elab<()> {
    let Some(global) = run.ctx.global_of_item(item) else {
        return Ok(());
    };
    fill_actions(run.ctx.cx_mut(), &[global], &mut run.check)?;
    Ok(())
}

/// Whether an error is a limit of the checker and no verdict on the program.
fn hit_a_limit(error: &ElabError) -> bool {
    match error {
        ElabError::Core(CoreError::TooDeep) => true,
        ElabError::Plain(diagnostic) => diagnostic.code == codes::CONST_EVALUATION_CUT_SHORT,
        _ => false,
    }
}

/// Whether a statement that failed keeps the global it declared: it has one,
/// and its type holds no unknown the failure left. The type is then written
/// with every solution in, as the type of a definition that passed is.
fn keeps_its_type(ctx: &mut Ctx, item: ItemRef) -> bool {
    let Some(global) = ctx.global_of_item(item) else {
        return false;
    };
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return false;
    };
    if has_unsolved_meta(ctx.cx(), ty).is_some() {
        return false;
    }
    zonk_global_ty(ctx, global).is_ok()
}

/// The recursions of a statement the structural check refuses and that have
/// no fuel yet, by the expression that writes each (`lang.md` 2.8 and 2.14).
/// A fault of the check is left to the passes over the core, which report it.
fn unproved(ctx: &mut Ctx, attempt: &Attempt, fuelled: &[SourceExpr]) -> Vec<SourceExpr> {
    if !can_fuel(ctx) {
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
        let site = match (one, attempt.made) {
            (Unproved::Global(_), Made::Defined(_, value)) => Some(ctx.written(value)),
            // A declaration has no body, so nothing in it calls its name.
            (Unproved::Global(_), Made::Declared(..)) => None,
            (Unproved::Fix(term), _) => ctx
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

/// The same for an attempt that did not finish: every local function and
/// every `loop` it made, each read alone (`recursion::fix_unproved`). Only a
/// recursion the attempt wrote, and not one the checker copied, names the
/// expression that writes it.
fn made_unproved(ctx: &mut Ctx, first_term: u32, fuelled: &[SourceExpr]) -> Vec<SourceExpr> {
    if !can_fuel(ctx) {
        return Vec::new();
    }
    let last = ctx.cx().store().term_count();
    let mut wanted = Vec::new();
    for index in first_term..last {
        let term = TermId::new(index);
        let Some(Term::Fix(fix)) = ctx.cx().store().term(term) else {
            continue;
        };
        // An `unbounded` loop owes nothing (`lang.md` 2.14).
        let opaque = ctx
            .cx()
            .store()
            .fix_data(fix)
            .is_none_or(|data| data.unfold == Unfold::Opaque);
        if opaque {
            continue;
        }
        let Some(site) = ctx
            .cx()
            .store()
            .origin(term)
            .and_then(|origin| ctx.written_at(origin))
        else {
            continue;
        };
        if fuelled.contains(&site) || wanted.contains(&site) {
            continue;
        }
        let refused = {
            let (cx, levels) = ctx.core_mut();
            recursion::fix_unproved(cx, levels, term)
        };
        if refused.unwrap_or(false) {
            wanted.push(site);
        }
    }
    wanted
}

/// A fuel is built from `Nat`, `Lt`, `Acc` and `wf_nat` of the prelude
/// (`lang.md` 2.8). A run whose prelude has not got them makes none, and the
/// structural check reports what it refused.
fn can_fuel(ctx: &Ctx) -> bool {
    let builtins = ctx.cx().signature().builtins();
    builtins.nat.is_some()
        && builtins.lt.is_some()
        && builtins.acc_type.is_some()
        && builtins.acc.is_some()
        && builtins.wf_nat.is_some()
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
                    "declare the class: `0 Type`, `1 Type`, `tracked Type` or `* Type`",
                )));
            }
            Expr::Function(id) => match ast.function(id).and_then(|data| data.result) {
                Some(result) => at = result,
                None => return Ok(()),
            },
            Expr::Marked {
                mark: Mark::Zero | Mark::Tracked,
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
/// resource from nothing, and for a value of type `Empty`, which is always
/// false. A declared type or function keeps its kind: its
/// class says whether it produces code.
fn value_kind(ctx: &mut Ctx, ty: TermId, kind: GlobalKind, loc: Loc) -> Elab<GlobalKind> {
    let value = ctx.eval(ty)?;
    let forced = ctx.force(&value)?;
    if matches!(forced, Value::Sort(..) | Value::Pi(..)) {
        return Ok(kind);
    }
    // A declared value of type `Empty` is always false, and the checker
    // believes what a declaration assumes (`lang.md` 2.2). A declared
    // function whose result is `Empty` only says that its binders never
    // hold together.
    let empty = ctx.cx().signature().builtins().empty;
    if matches!(forced, Value::TypeCon(id, _) if Some(id) == empty) {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
                loc,
                "a declared value of type `Empty` is a value from nothing, and it is always false: declare a function whose result is `Empty`, whose binders never hold together",
            )
            .with_data("type", Data::str("Empty")),
        ));
    }
    match roles::class_here(ctx, &value)? {
        class @ (Class4::One | Class4::Tracked) => Err(value_used_once(ctx, &value, class, loc)),
        Class4::Zero => Ok(kind),
        // A declared value in the program is an address, which the linker
        // gives: any other would be a load from a symbol at each mention
        // (`lang.md` 2.2).
        Class4::Many | Class4::Unknown => {
            let reference = ctx.cx().signature().builtins().ref_type;
            match &forced {
                Value::Rigid(Head::Global(former), _) if Some(*former) == reference => Ok(kind),
                _ => Err(value_from_a_symbol(ctx, &value, loc)),
            }
        }
    }
}

/// LUS2031: a declared value in the program whose type is no `Ref(T)`
/// (`lang.md` 2.2).
fn value_from_a_symbol(ctx: &mut Ctx, ty: &Value, loc: Loc) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a declared value of `{text}` would be a load from a symbol at each mention: declare its address, a `Ref({text})`, and read it with `.deref`"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// LUS2031: a declared or top-level value of a class that is used once, `1`
/// or `tracked` (`lang.md` 2.2).
fn value_used_once(ctx: &mut Ctx, ty: &Value, class: Class4, loc: Loc) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let class = roles::class_text(class);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a top-level value of `{text}`, of class `{class}`, would be a fresh resource at each mention: write a function that gives it"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// Which of the two forms a statement is.
#[derive(Clone, Copy)]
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
    let ty_written = ty;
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
    mark_checker_function(ctx, global, ty_written)?;
    note_builtin(ctx, Builtin::Global(global));
    // A declared value whose type is a `Ref(T)` has a `Device`
    // (`lang.md` 4.2). The ones declared before `Device` get theirs where
    // `device.lus` declares it.
    if is_extern {
        match ctx.cx().signature().builtins().device == Some(global) {
            true => crate::devices::declare_all(ctx)?,
            false => crate::devices::declare(ctx, global)?,
        }
    }
    Ok(())
}

/// A function whose result is written `Const U` runs in the checker at every
/// call (`lang.md` 2.15): its global says so, and a call of it is refused
/// until the checker's memory is built.
fn mark_checker_function(ctx: &mut Ctx, global: GlobalId, written: ExprId) -> Elab<()> {
    let runs = ctx
        .ast()
        .is_some_and(|ast| function::result_is_const(ast, written));
    if runs {
        ctx.cx_mut().signature_mut().set_runs_in_checker(global)?;
    }
    Ok(())
}

/// `name [: T] = value;`.
fn define(
    ctx: &mut Ctx,
    closed: &mut Table,
    attempt: &Attempt,
    declared: Option<ExprId>,
    value: ExprId,
) -> Elab<()> {
    let (item, name) = (attempt.item, attempt.name);
    // A forward declaration gave the global its type already, and inside its
    // own cycle its name is read as the self name (`lang.md` 2.2).
    let forward = ctx.global_of_item(item).map(|_| attempt.sym);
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
    // A call that is the whole value may be the call of `memory.static`,
    // which stands here and nowhere else (`lang.md` 2.2).
    let site = matches!(ctx.expr(value), Expr::Call { .. }).then_some(value);
    let outside = ctx.set_static_site(site);
    let made = value_of_definition(ctx, value, expected.as_ref(), forward);
    let makes_a_cell = site.is_some() && ctx.set_static_site(outside).is_none();
    let (term, ty) = made?;
    // A `const` is run before the holes are decided: its unknown is one of
    // the definition's, and what it runs never reads a proof.
    let skipped = crate::constant::settle(ctx, closed)?;
    ctx.end_of_definition()?;
    check_classes(ctx)?;
    crate::constant::check_keys(ctx)?;
    let term = zonked(ctx, term)?;
    // What is handed on holds no unknown: one nothing solved is the error of
    // the hole it stands for (`lang.md` 3.1).
    if let Some(unknown) = has_unsolved_meta(ctx.cx(), term) {
        return Err(ElabError::Unsolved(unknown));
    }
    // The call of `memory.static` is no body: the definition is a cell, a
    // name with a type, and a call the checker runs writes no `const`
    // (`lang.md` 2.15).
    if makes_a_cell {
        crate::statics::define(ctx, item, name, term, &ty)?;
        if let Some(global) = ctx.global_of_item(item) {
            zonk_global_ty(ctx, global)?;
        }
        return Ok(());
    }
    // A definition of class `0`, a `0 function` or a ghost constant among
    // them, has no runtime code, so nothing in it is a closed computation
    // (`lang.md` 2.15).
    let ghost = ctx
        .global_of_item(item)
        .is_some_and(|global| ctx.cx().signature().is_ghost(global));
    // The body of a function the checker runs is no code that runs: every
    // call in it is computed already, so none is asked a `const` (`lang.md`
    // 2.15).
    let checker_runs = declared.into_iter().chain([value]).any(|written| {
        ctx.ast()
            .is_some_and(|ast| function::result_is_const(ast, written))
    });
    if !ghost && !checker_runs && roles::class_here(ctx, &ty)? != Class4::Zero {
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
    let class = roles::class_here(ctx, &ty)?;
    if matches!(class, Class4::One | Class4::Tracked) {
        let loc = ctx.definition_loc();
        return Err(value_used_once(ctx, &ty, class, loc));
    }
    for written in declared.into_iter().chain([value]) {
        mark_checker_function(ctx, global, written)?;
    }
    note_builtin(ctx, Builtin::Global(global));
    Ok(())
}

/// Checks by class every type the definition put where a sort with a class
/// is expected, an argument given to a binder of type `c Type` or any other
/// place, now that its holes are decided: `* Type` takes a type of class `*`,
/// `1 Type` one of class `1` or `*` or not known, `0 Type` one of class `0`
/// (`lang.md` 1.3). A mismatch is LUS2019.
fn check_classes(ctx: &mut Ctx) -> Elab<()> {
    for mut check in ctx.take_class_checks() {
        // The argument may have been an unknown where it was noted; it is
        // read again with every solution written in, under the variables of
        // that scope.
        let depth = Lvl(u32::try_from(check.types.len()).unwrap_or(u32::MAX));
        let env = Env::empty().extend((0..depth.0).map(|level| Value::var(Lvl(level))));
        let term = zonk(ctx.cx_mut(), depth, check.arg)?;
        let arg = ctx.eval_in(&env, term)?;
        if let Some(kept) = check.kept {
            never_stored(ctx, (&check.types, &check.names), &arg, check.loc, kept)?;
            continue;
        }
        // A `match` that does not reduce is checked branch by branch, and
        // the branch the sort does not hold is what is shown (rule 2 of
        // `lang.md` 1.3).
        let locals = Locals::Types(&check.types);
        let Some(misfit) = lus_core::class::misfit(ctx.cx(), locals, &arg, check.sort)? else {
            continue;
        };
        let branch = misfit.term.and_then(|term| ctx.cx().store().origin(term));
        if let Some(origin) = branch {
            check.loc = ctx.loc(origin);
        }
        let text = ctx.show_under(&misfit.ty, &check.names, &misfit.under);
        let found = roles::class_text(misfit.class);
        let wanted = check.sort.as_str();
        let message =
            format!("`{text}` is of class `{found}`, and a type of `{wanted} Type` stands here");
        return Err(ElabError::of(
            Diagnostic::new(codes::CLASS_ARGUMENT_DOES_NOT_FIT, check.loc, message)
                .with_data("argument", Data::str(text))
                .with_data("class", Data::str(found))
                .with_data("wanted", Data::str(wanted)),
        ));
    }
    Ok(())
}

/// Why LUS4025 stands (`lang.md` 4.8).
const NEVER_STORED: &str =
    "a mask or an open invariant is a binder or a result of a function, and nothing else";

/// LUS4025: a type that is kept mentions a `Mask`, a `RootMask`, an `Above`
/// or an `Opened`, which are binders and results of functions and nothing
/// else (`lang.md` 4.8). `scope` is the types and the names of the variables
/// `ty` stands under, and `kept` says where it is kept.
pub fn never_stored(
    ctx: &mut Ctx,
    scope: (&[Value], &[Name]),
    ty: &Value,
    loc: Loc,
    kept: &str,
) -> Elab<()> {
    let (types, names) = scope;
    let (cx, levels) = ctx.core_mut();
    let Some(found) = lus_core::depth::stored(cx, levels, Locals::Types(types), ty)? else {
        return Ok(());
    };
    let mention = ctx.show_under(&found.ty, names, &found.under);
    let whole = ctx.show_under(ty, names, &[]);
    let path: Vec<String> = found.path.iter().map(|name| ctx.text_of(*name)).collect();
    let mut diagnostic = Diagnostic::new(
        codes::MASK_OR_OPEN_INVARIANT_STORED,
        loc,
        match mention == whole {
            true => format!("`{whole}` is {kept}: {NEVER_STORED}"),
            false => {
                format!("`{whole}` is {kept}, and it mentions `{mention}`: {NEVER_STORED}")
            }
        },
    )
    .with_data("type", Data::str(whole))
    .with_data("mention", Data::str(mention))
    .with_data("where", Data::str(kept));
    if !path.is_empty() {
        diagnostic = diagnostic.with_data("path", Data::str(path.join(".")));
    }
    Err(ElabError::of(diagnostic))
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
    forward: Option<Symbol>,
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
        let (term, ty) = elaborate_value(ctx, value, expected, forward)?;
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
/// definition itself as its self name. `forward` is the name of a definition
/// that a forward declaration put in scope before it.
fn elaborate_value(
    ctx: &mut Ctx,
    value: ExprId,
    expected: Option<&Value>,
    forward: Option<Symbol>,
) -> Elab<(TermId, Value)> {
    let function = match ctx.expr(value) {
        Expr::Function(id) => Some((id, PiClass::Computed)),
        Expr::Marked {
            mark: mark @ (Mark::Zero | Mark::Tracked),
            inner,
        } => match ctx.expr(inner) {
            Expr::Function(id) if mark == Mark::Zero => Some((id, PiClass::Zero)),
            Expr::Function(id) => Some((id, PiClass::Tracked)),
            _ => None,
        },
        _ => None,
    };
    if let Some((id, class)) = function {
        // One whose recursion the structural check refused takes a fuel the
        // checker makes, and a call of its forward-declared name inside it is
        // a call of that fuelled function (`lang.md` 2.2 and 2.14).
        let fuelled =
            ctx.is_fuelled(value) && ctx.function(id).is_some_and(|data| data.body.is_some());
        let (term, ty) = match fuelled {
            true => crate::loops::function_with_fuel_named(ctx, value, id, false, class, forward)?,
            false => function::infer_function_of_class(ctx, value, id, SelfAs::Definition, class)?,
        };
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
            Err(value_used_once(ctx, &value, Class4::One, loc))
        }
        Written::Tracked => {
            let value = ctx.eval(ty)?;
            let loc = ctx.definition_loc();
            Err(value_used_once(ctx, &value, Class4::Tracked, loc))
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

/// Declares the `RootMask` of the first thread, `RootMask(invariant.first)`,
/// once the library has declared both names. No name of a program reaches
/// it: it is bound around the body of `main`, and nowhere else (`lang.md`
/// 4.2 and 4.8). It is a token, so nothing of it is in the program.
fn declare_first_root(ctx: &mut Ctx, root_mask: GlobalId) {
    let Some(first) = ctx.cx().signature().builtins().first else {
        return;
    };
    let origin = Origin::CHECKER;
    let former = ctx.add(Term::Global(root_mask), origin);
    let thread = ctx.add(Term::Global(first), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[thread]);
    let ty = ctx.add(Term::App(former, range), origin);
    let name = ctx.made_name("RootMask(invariant.first)");
    let global = ctx.declare_global(
        None,
        GlobalDecl {
            name,
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().builtins_mut().first_root = Some(global);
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
/// the checker knows, in the module of the library that declares it and in
/// no other.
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
    // The facts of the library that speak of a token that is gone or
    // shared, which the search reads (`lang.md` 4.6).
    if let Some(id) = global
        && module.starts_with("std.")
        && matches!(
            name.as_str(),
            "Frozen" | "Invariant" | "Permanent" | "Exposed"
        )
    {
        ctx.note_read_fact(id);
    }
    // The functions that state what holds of the tokens in scope
    // (`lang.md` 4.6).
    if let Some(id) = global
        && module == "std.memory"
    {
        ctx.token_facts_mut().note(&name, id);
    }
    // The declared types of the library that `Objective` answers by name
    // and not by their class (`lang.md` 3.8): a token that every thread
    // holds as it is, and a fact that says what its thread has seen.
    if let Some(id) = global {
        let answer = match (module.as_str(), name.as_str()) {
            ("std.invariant", "Invariant" | "Permanent" | "Stake")
            | ("std.ghost", "Own")
            | ("std.memory", "Alloc")
            | ("std.atomic", "Cell" | "SeqCell" | "Wrote")
            | ("std.prophecy", "Prophecy")
            | ("std.threads", "Thread") => Some(true),
            ("std.memory", "Access" | "Frozen")
            | ("std.invariant", "Mask" | "Above")
            | (
                "std.atomic",
                "In" | "Seen" | "Turn" | "Pending" | "Released" | "Acquires" | "Releases",
            ) => Some(false),
            _ => None,
        };
        if let Some(answer) = answer {
            ctx.cx_mut().signature_mut().set_objective(id, answer);
        }
    }
    if let (("std.invariant", "RootMask"), Builtin::Global(id)) =
        ((module.as_str(), name.as_str()), &what)
    {
        declare_first_root(ctx, *id);
    }
    let builtins = ctx.cx_mut().signature_mut().builtins_mut();
    match (module.as_str(), name.as_str(), what) {
        ("std.prelude", "Objective", Builtin::Global(id)) => builtins.objective = Some(id),
        ("std.atomic", "At", Builtin::Global(id)) => builtins.at = Some(id),
        ("std.prelude", "depth", Builtin::Global(id)) => builtins.depth = Some(id),
        ("std.invariant", "Mask", Builtin::Global(id)) => builtins.mask = Some(id),
        ("std.invariant", "RootMask", Builtin::Global(id)) => builtins.root_mask = Some(id),
        ("std.invariant", "Above", Builtin::Global(id)) => builtins.above = Some(id),
        ("std.invariant", "first", Builtin::Global(id)) => builtins.first = Some(id),
        ("std.memory", "static", Builtin::Global(id)) => builtins.static_cell = Some(id),
        // What is given to each of these to keep mentions no mask
        // (`lang.md` 4.8).
        ("std.threads", "spawn", Builtin::Global(id)) => builtins.spawn = Some(id),
        ("std.threads", "Thread", Builtin::Global(id)) => builtins.thread = Some(id),
        ("std.invariant", "create", Builtin::Global(id)) => builtins.create = Some(id),
        ("std.trade", "make", Builtin::Global(id)) => builtins.trade_make = Some(id),
        ("std.invariant", "Invariant", Builtin::Global(id)) => builtins.invariant = Some(id),
        // What the rule of an atomic invariant reads (`lang.md` 4.8): the
        // `Opened`, the kind, the instructions of `lang.md` 4.10 and
        // `resolve`, which stands beside one.
        ("std.invariant", "Opened", Builtin::Global(id)) => builtins.opened = Some(id),
        ("std.invariant", "Kind", Builtin::Type(id)) => builtins.kind = Some(id),
        ("std.atomic", "load", Builtin::Global(id)) => builtins.instructions[0] = Some(id),
        ("std.atomic", "store", Builtin::Global(id)) => builtins.instructions[1] = Some(id),
        ("std.atomic", "compare_exchange", Builtin::Global(id)) => {
            builtins.instructions[2] = Some(id);
        }
        ("std.atomic", "fetch_add", Builtin::Global(id)) => builtins.instructions[3] = Some(id),
        ("std.atomic", "fetch_sub", Builtin::Global(id)) => builtins.instructions[4] = Some(id),
        ("std.atomic", "fence", Builtin::Global(id)) => builtins.instructions[5] = Some(id),
        ("std.atomic", "seq_load", Builtin::Global(id)) => {
            builtins.sequential_instructions[0] = Some(id);
        }
        ("std.atomic", "seq_store", Builtin::Global(id)) => {
            builtins.sequential_instructions[1] = Some(id);
        }
        ("std.atomic", "seq_compare_exchange", Builtin::Global(id)) => {
            builtins.sequential_instructions[2] = Some(id);
        }
        ("std.atomic", "seq_fetch_add", Builtin::Global(id)) => {
            builtins.sequential_instructions[3] = Some(id);
        }
        ("std.atomic", "seq_fetch_sub", Builtin::Global(id)) => {
            builtins.sequential_instructions[4] = Some(id);
        }
        ("std.prophecy", "resolve", Builtin::Global(id)) => builtins.resolve = Some(id),
        ("std.trade", "Trade", Builtin::Global(id)) => builtins.trade = Some(id),
        ("std.prelude", "Nat", Builtin::Type(id)) => builtins.nat = Some(id),
        ("std.prelude", "add", Builtin::Global(id)) => builtins.add = Some(id),
        ("std.prelude", "sub", Builtin::Global(id)) => builtins.sub = Some(id),
        ("std.prelude", "half", Builtin::Global(id)) => builtins.half = Some(id),
        ("std.prelude", "pow2", Builtin::Global(id)) => builtins.pow2 = Some(id),
        ("std.prelude", "mul", Builtin::Global(id)) => builtins.mul = Some(id),
        ("std.prelude", "div", Builtin::Global(id)) => builtins.div = Some(id),
        ("std.prelude", "rem", Builtin::Global(id)) => builtins.rem = Some(id),
        ("std.prelude", "bitwise", Builtin::Global(id)) => builtins.bitwise = Some(id),
        ("std.prelude", "int_diff", Builtin::Global(id)) => builtins.int_diff = Some(id),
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
        ("std.prelude", "Empty", Builtin::Type(id)) => builtins.empty = Some(id),
        ("std.prelude", "Lex", Builtin::Type(id)) => builtins.lex = Some(id),
        ("std.prelude", "NoSize", Builtin::Global(id)) => builtins.no_size = Some(id),
        ("std.prelude", "Filled", Builtin::Global(id)) => builtins.filled = Some(id),
        // What the fuel the checker makes is built from (`lang.md` 2.8 and
        // 2.14).
        ("std.prelude", "Acc", Builtin::Type(id)) => builtins.acc_type = Some(id),
        ("std.prelude", "wf_nat", Builtin::Global(id)) => builtins.wf_nat = Some(id),
        ("std.prelude", "wf_lex", Builtin::Global(id)) => builtins.wf_lex = Some(id),
        ("std.machine", "u64", Builtin::Global(id)) => builtins.u64_type = Some(id),
        // The one former of the integer types and the types of its two
        // keys (`lang.md` 2.11), and `Int`, which a literal may be.
        ("std.machine", "Integer", Builtin::Global(id)) => builtins.integer = Some(id),
        ("std.machine", "Sign", Builtin::Type(id)) => builtins.sign = Some(id),
        ("std.machine", "Width", Builtin::Type(id)) => builtins.width = Some(id),
        ("std.prelude", "Int", Builtin::Type(id)) => builtins.int = Some(id),
        ("std.machine", "nat", Builtin::Global(id)) => builtins.nat_of_u64 = Some(id),
        ("std.machine", "nat_inj", Builtin::Global(id)) => builtins.nat_inj = Some(id),
        ("std.machine", "int_inj", Builtin::Global(id)) => builtins.int_inj = Some(id),
        ("std.machine", "int", Builtin::Global(id)) => builtins.int_of = Some(id),
        ("std.machine", "nat_op", Builtin::Global(id)) => builtins.nat_op = Some(id),
        ("std.machine", "int_op", Builtin::Global(id)) => builtins.int_op = Some(id),
        // The functions and the orders decided arithmetic interprets beside
        // `add`, `sub` and `half` (`lang.md` 3.1).
        ("std.prelude", "int_neg", Builtin::Global(id)) => builtins.int_neg = Some(id),
        ("std.prelude", "int_add", Builtin::Global(id)) => builtins.int_add = Some(id),
        ("std.prelude", "int_sub", Builtin::Global(id)) => builtins.int_sub = Some(id),
        ("std.prelude", "int_mul", Builtin::Global(id)) => builtins.int_mul = Some(id),
        ("std.prelude", "int_div", Builtin::Global(id)) => builtins.int_div = Some(id),
        ("std.prelude", "int_rem", Builtin::Global(id)) => builtins.int_rem = Some(id),
        ("std.prelude", "int_floor", Builtin::Global(id)) => builtins.int_floor = Some(id),
        ("std.prelude", "int_mod", Builtin::Global(id)) => builtins.int_mod = Some(id),
        ("std.prelude", "IntLe", Builtin::Global(id)) => builtins.int_le = Some(id),
        ("std.prelude", "IntLt", Builtin::Global(id)) => builtins.int_lt = Some(id),
        ("std.memory", "eq_ref", Builtin::Global(id)) => builtins.eq_ref = Some(id),
        // What the operators are sugar for (`lang.md` 2.12): each operation
        // once for the eight types, or the five of a library that has `u64`
        // alone.
        ("std.machine", name, Builtin::Global(id))
            if lus_core::integer::Operation::of_name(name).is_some() =>
        {
            if let Some(op) = lus_core::integer::Operation::of_name(name)
                && let Some(slot) = builtins.operations.get_mut(op.slot())
            {
                *slot = Some(id);
            }
        }
        // The other forms that reduce on literals (`lang.md` 2.15): the
        // wrapping ones, the checked ones and the conversions.
        ("std.machine", "add_wrap", Builtin::Global(id)) => builtins.wrapping[0] = Some(id),
        ("std.machine", "sub_wrap", Builtin::Global(id)) => builtins.wrapping[1] = Some(id),
        ("std.machine", "mul_wrap", Builtin::Global(id)) => builtins.wrapping[2] = Some(id),
        ("std.machine", "add_checked", Builtin::Global(id)) => builtins.checked[0] = Some(id),
        ("std.machine", "sub_checked", Builtin::Global(id)) => builtins.checked[1] = Some(id),
        ("std.machine", "mul_checked", Builtin::Global(id)) => builtins.checked[2] = Some(id),
        ("std.machine", "div_checked", Builtin::Global(id)) => builtins.checked[3] = Some(id),
        ("std.machine", "rem_checked", Builtin::Global(id)) => builtins.checked[4] = Some(id),
        ("std.machine", "shl_checked", Builtin::Global(id)) => builtins.checked[5] = Some(id),
        ("std.machine", "shr_checked", Builtin::Global(id)) => builtins.checked[6] = Some(id),
        ("std.machine", "convert", Builtin::Global(id)) => builtins.conversions[0] = Some(id),
        ("std.machine", "convert_checked", Builtin::Global(id)) => {
            builtins.conversions[1] = Some(id);
        }
        ("std.machine", "convert_wrap", Builtin::Global(id)) => {
            builtins.conversions[2] = Some(id);
        }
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
        ("std.memory", "array_len", Builtin::Global(id)) => builtins.array_len = Some(id),
        // The parts of a token, with their functions and their orders, and
        // the size of a type: what decided arithmetic reads of them
        // (`lang.md` 3.1).
        ("std.memory", "Part", Builtin::Global(id)) => builtins.part = Some(id),
        ("std.memory", "part_sum", Builtin::Global(id)) => builtins.part_sum = Some(id),
        ("std.memory", "part_half", Builtin::Global(id)) => builtins.part_half = Some(id),
        ("std.memory", "part_of", Builtin::Global(id)) => builtins.part_of = Some(id),
        ("std.memory", "PartLe", Builtin::Global(id)) => builtins.part_le = Some(id),
        ("std.memory", "PartLt", Builtin::Global(id)) => builtins.part_lt = Some(id),
        ("std.memory", "size", Builtin::Global(id)) => builtins.size = Some(id),
        ("std.memory", "address", Builtin::Global(id)) => builtins.address = Some(id),
        ("std.memory", "align", Builtin::Global(id)) => builtins.align = Some(id),
        ("std.bytes", "Byte", Builtin::Global(id)) => builtins.byte = Some(id),
        ("std.bytes", "Unaligned", Builtin::Global(id)) => builtins.unaligned = Some(id),
        ("std.bytes", "pack", Builtin::Global(id)) => builtins.pack = Some(id),
        // An address is a value and the right to use it a token: the formers
        // of both, which the forms of memory are typed with (`lang.md` 2.10
        // and 4.2).
        ("std.memory", "Ref", Builtin::Global(id)) => builtins.ref_type = Some(id),
        ("std.memory", "Access", Builtin::Global(id)) => builtins.access = Some(id),
        ("std.memory", "Alloc", Builtin::Global(id)) => builtins.alloc = Some(id),
        ("std.memory", "Frozen", Builtin::Global(id)) => builtins.frozen = Some(id),
        ("std.memory", "Shell", Builtin::Global(id)) => builtins.shell = Some(id),
        ("std.prelude", "Full", Builtin::Type(id)) => builtins.full = Some(id),
        ("std.prelude", "Splits", Builtin::Global(id)) => builtins.splits = Some(id),
        // What a read and a write through an address stand for, and the
        // addresses inside an array (`lang.md` 2.10).
        ("std.memory", "read", Builtin::Global(id)) => builtins.read = Some(id),
        ("std.memory", "move_out", Builtin::Global(id)) => builtins.move_out = Some(id),
        ("std.memory", "write", Builtin::Global(id)) => builtins.write = Some(id),
        ("std.memory", "set", Builtin::Global(id)) => builtins.set = Some(id),
        ("std.memory", "read_at", Builtin::Global(id)) => builtins.read_at = Some(id),
        ("std.memory", "move_out_at", Builtin::Global(id)) => builtins.move_out_at = Some(id),
        ("std.memory", "write_at", Builtin::Global(id)) => builtins.write_at = Some(id),
        ("std.memory", "set_at", Builtin::Global(id)) => builtins.set_at = Some(id),
        ("std.memory", "at_cell", Builtin::Global(id)) => builtins.at_cell = Some(id),
        ("std.memory", "at_offset", Builtin::Global(id)) => builtins.at_offset = Some(id),
        ("std.memory", "index", Builtin::Global(id)) => builtins.index = Some(id),
        ("std.memory", "slice", Builtin::Global(id)) => builtins.slice = Some(id),
        ("std.memory", "alloca", Builtin::Global(id)) => builtins.alloca = Some(id),
        ("std.memory", "offset_of_offset", Builtin::Global(id)) => {
            builtins.offset_of_offset = Some(id);
        }
        ("std.memory", "cell_of_offset", Builtin::Global(id)) => {
            builtins.cell_of_offset = Some(id);
        }
        ("std.memory", "offset_whole", Builtin::Global(id)) => builtins.offset_whole = Some(id),
        // The moves of the checker, and the facts it states of the tokens it
        // holds (`lang.md` 4.6).
        ("std.memory", "forget", Builtin::Global(id)) => builtins.forget = Some(id),
        ("std.memory", "forget_at", Builtin::Global(id)) => builtins.forget_at = Some(id),
        ("std.memory", "spread", Builtin::Global(id)) => builtins.spread = Some(id),
        ("std.memory", "gather", Builtin::Global(id)) => builtins.gather = Some(id),
        ("std.memory", "split_part", Builtin::Global(id)) => builtins.split_part = Some(id),
        ("std.memory", "join_part", Builtin::Global(id)) => builtins.join_part = Some(id),
        ("std.memory", "cut", Builtin::Global(id)) => builtins.cut_range = Some(id),
        ("std.memory", "mend", Builtin::Global(id)) => builtins.mend_range = Some(id),
        ("std.memory", "as_cell", Builtin::Global(id)) => builtins.as_cell = Some(id),
        ("std.memory", "as_array", Builtin::Global(id)) => builtins.as_array = Some(id),
        ("std.memory", "freeze", Builtin::Global(id)) => builtins.freeze = Some(id),
        ("std.memory", "thaw", Builtin::Global(id)) => builtins.thaw = Some(id),
        ("std.memory", "leak", Builtin::Global(id)) => builtins.leak = Some(id),
        ("std.memory", "split_alloc", Builtin::Global(id)) => builtins.split_alloc = Some(id),
        ("std.memory", "join_alloc", Builtin::Global(id)) => builtins.join_alloc = Some(id),
        ("std.device", "Device", Builtin::Global(id)) => builtins.device = Some(id),
        ("std.device", "split_device", Builtin::Global(id)) => builtins.split_device = Some(id),
        ("std.device", "join_device", Builtin::Global(id)) => builtins.join_device = Some(id),
        // The other tokens that are split and joined by part (`lang.md` 4.6).
        ("std.invariant", "Stake", Builtin::Global(id)) => builtins.stake = Some(id),
        ("std.invariant", "split_stake", Builtin::Global(id)) => builtins.split_stake = Some(id),
        ("std.invariant", "join_stake", Builtin::Global(id)) => builtins.join_stake = Some(id),
        ("std.atomic", "Seen", Builtin::Global(id)) => builtins.seen = Some(id),
        ("std.atomic", "split_seen", Builtin::Global(id)) => builtins.split_seen = Some(id),
        ("std.atomic", "join_seen", Builtin::Global(id)) => builtins.join_seen = Some(id),
        ("std.memory", "bounded", Builtin::Global(id)) => builtins.bounded = Some(id),
        ("std.memory", "apart", Builtin::Global(id)) => builtins.apart = Some(id),
        ("std.memory", "apart_ranges", Builtin::Global(id)) => builtins.apart_ranges = Some(id),
        ("std.memory", "agree", Builtin::Global(id)) => builtins.agree = Some(id),
        ("std.memory", "below_frozen", Builtin::Global(id)) => builtins.below_frozen = Some(id),
        ("std.memory", "placed", Builtin::Global(id)) => builtins.placed = Some(id),
        // The address of the bytes of a cell and the moves between the
        // access to a cell and the access to its bytes (`lang.md` 2.10 and
        // 4.6).
        ("std.bytes", "bytes_of", Builtin::Global(id)) => builtins.bytes_of = Some(id),
        ("std.bytes", "value_at", Builtin::Global(id)) => builtins.value_at = Some(id),
        ("std.bytes", "value_at_bytes_of", Builtin::Global(id)) => {
            builtins.value_at_bytes_of = Some(id);
        }
        ("std.bytes", "bytes_of_value_at", Builtin::Global(id)) => {
            builtins.bytes_of_value_at = Some(id);
        }
        ("std.bytes", "from_to_bytes", Builtin::Global(id)) => builtins.from_to_bytes = Some(id),
        ("std.bytes", "aligned_bytes", Builtin::Global(id)) => builtins.aligned_bytes = Some(id),
        ("std.bytes", "Valid", Builtin::Global(id)) => builtins.valid = Some(id),
        ("std.bytes", "Kept", Builtin::Global(id)) => builtins.kept = Some(id),
        ("std.bytes", "numbers", Builtin::Global(id)) => builtins.numbers = Some(id),
        ("std.bytes", "to_bytes", Builtin::Global(id)) => builtins.to_bytes = Some(id),
        ("std.bytes", "number", Builtin::Global(id)) => builtins.byte_number = Some(id),
        ("std.bytes", "piece", Builtin::Global(id)) => builtins.byte_piece = Some(id),
        ("std.bytes", "as_bytes", Builtin::Global(id)) => builtins.as_bytes = Some(id),
        ("std.bytes", "as_full_bytes", Builtin::Global(id)) => {
            builtins.as_full_bytes = Some(id);
        }
        ("std.bytes", "as_value", Builtin::Global(id)) => builtins.as_value = Some(id),
        ("std.bytes", "as_uninit", Builtin::Global(id)) => builtins.as_uninit = Some(id),
        // The type of an array, which the checker knows as it knows `Ref`
        // (`lang.md` 2.10).
        ("std.prelude", "Array", Builtin::Global(id)) => builtins.array = Some(id),
        // The content of a cell and of an array (`lang.md` 2.10).
        ("std.prelude", "Content", Builtin::Type(id)) => builtins.content = Some(id),
        ("std.prelude", "contents", Builtin::Global(id)) => builtins.contents = Some(id),
        // What `[a, b]` and `[e; n]` are in an erased position, and the
        // functions over the content of an array (`lang.md` 2.10).
        ("std.prelude", "List", Builtin::Type(id)) => builtins.list = Some(id),
        ("std.prelude", "content_at", Builtin::Global(id)) => builtins.content_at = Some(id),
        ("std.prelude", "update", Builtin::Global(id)) => builtins.update = Some(id),
        ("std.prelude", "take", Builtin::Global(id)) => builtins.take = Some(id),
        ("std.prelude", "drop", Builtin::Global(id)) => builtins.drop = Some(id),
        ("std.prelude", "append", Builtin::Global(id)) => builtins.append = Some(id),
        ("std.prelude", "replicate", Builtin::Global(id)) => builtins.replicate = Some(id),
        ("std.prelude", "set_nth", Builtin::Global(id)) => builtins.set_nth = Some(id),
        ("std.prelude", "length", Builtin::Global(id)) => builtins.length = Some(id),
        // The decision a split on an index is a `match` on, and the lemmas
        // the steps of the contents are (`lang.md` 3.1).
        ("std.prelude", "eq_nat", Builtin::Global(id)) => builtins.eq_nat = Some(id),
        ("std.prelude", "content_at_update_same", Builtin::Global(id)) => {
            builtins.content_at_update_same = Some(id);
        }
        ("std.prelude", "content_at_update_other", Builtin::Global(id)) => {
            builtins.content_at_update_other = Some(id);
        }
        ("std.prelude", "content_at_append_left", Builtin::Global(id)) => {
            builtins.content_at_append_left = Some(id);
        }
        ("std.prelude", "content_at_append_right", Builtin::Global(id)) => {
            builtins.content_at_append_right = Some(id);
        }
        ("std.prelude", "content_at_replicate", Builtin::Global(id)) => {
            builtins.content_at_replicate = Some(id);
        }
        ("std.prelude", "content_at_contents", Builtin::Global(id)) => {
            builtins.content_at_contents = Some(id)
        }
        ("std.prelude", "content_at_take", Builtin::Global(id)) => {
            builtins.content_at_take = Some(id)
        }
        ("std.prelude", "take_one", Builtin::Global(id)) => builtins.take_one = Some(id),
        ("std.prelude", "drop_one", Builtin::Global(id)) => builtins.drop_one = Some(id),
        ("std.prelude", "append_take_drop", Builtin::Global(id)) => {
            builtins.append_take_drop = Some(id);
        }
        ("std.prelude", "mend_cell", Builtin::Global(id)) => builtins.mend_cell = Some(id),
        ("std.prelude", "mend_update", Builtin::Global(id)) => builtins.mend_update = Some(id),
        ("std.prelude", "array_eq", Builtin::Global(id)) => builtins.array_eq = Some(id),
        ("std.prelude", "drop_drop", Builtin::Global(id)) => builtins.drop_drop = Some(id),
        ("std.prelude", "mend_range", Builtin::Global(id)) => {
            builtins.pieces_of_range = Some(id);
        }
        ("std.prelude", "content_at_drop", Builtin::Global(id)) => {
            builtins.content_at_drop = Some(id)
        }
        ("std.prelude", "length_update", Builtin::Global(id)) => builtins.length_update = Some(id),
        ("std.prelude", "length_append", Builtin::Global(id)) => builtins.length_append = Some(id),
        ("std.prelude", "length_take", Builtin::Global(id)) => builtins.length_take = Some(id),
        ("std.prelude", "length_take_any", Builtin::Global(id)) => {
            builtins.length_take_any = Some(id);
        }
        ("std.prelude", "length_drop", Builtin::Global(id)) => builtins.length_drop = Some(id),
        ("std.prelude", "length_contents", Builtin::Global(id)) => {
            builtins.length_contents = Some(id)
        }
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
/// for `lt` and `lt_u64` the proposition of the `Dec` and its negation, for
/// `eq` and `eq_u64` the negation, for `add_u64_checked` and each checked
/// form the refutation its `.Error` carries.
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
        ("lt_u64" | "lt", [proposition]) => {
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
        ("eq_u64" | "eq", [proposition]) => {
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
        (_, [_, reason]) => {
            // The refutation a checked form carries in its `.Error`.
            let checked = ctx.cx().signature().builtins().checked;
            if let Some(form) = checked.iter().position(|slot| *slot == Some(id)) {
                let refuted = pi(ctx, *reason);
                let misses = decided(ctx, refuted);
                let equations = &mut ctx.cx_mut().signature_mut().builtins_mut().equations;
                if let Some(slot) = equations.misses.get_mut(form) {
                    *slot = Some(misses);
                }
            }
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
