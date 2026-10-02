//! Function types and functions, and which binders are implicit
//! (`lang.md` 2.3).
//!
//! The implicit test reads the text of the signature and never what
//! unification found, so a call is written the same way wherever it stands.
//! Constructors and tuple types ask the same question, so [`implicit_binders`]
//! is where it is answered once.

use lus_core::class::Class4;
use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, LevelId, Mark, Name, Origin, TelescopeId, TermId};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{Binder, LetData, PiClass, Role, SortClass, Term, Unfold, Written};
use lus_core::value::{Env, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ast, Binder as AstBinder, Branch, CtorDecl, Expr, ExprId, FieldPat};
use lus_syntax::ast::{FunctionData, FunctionId};
use lus_syntax::ast::{Mark as AstMark, NodeId, Pat, PatId, Range, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::fix;
use crate::roles::{self, Callee, Entry};

/// How deep the walk over the text of a signature goes. The parser stops at a
/// nesting of 256, so nothing real reaches this.
const MAX_WALK: u32 = 512;

/// Whether the self name of a function is the top-level definition being
/// elaborated.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfAs {
    /// The function is the whole value of the definition, so its self name is
    /// that global.
    Definition,
    /// Anywhere else: the self name makes a `Fix`.
    Local,
}

/// One binder of a signature, as the context holds it.
pub struct SignatureLocal {
    /// Its name as the source wrote it.
    pub sym: Option<Symbol>,
    /// Its name, for printing.
    pub name: Name,
    /// Its type, under the binders before it.
    pub ty: Value,
    /// Its mark.
    pub mark: Mark,
}

/// A function type as elaboration produces it. The binders are in scope when this is
/// given back; the caller drops them with `Ctx::truncate_locals(outer)`.
pub struct FunctionSignature {
    /// The binders, with their marks and their implicit flags.
    pub telescope: TelescopeId,
    /// The result type, under the binders.
    pub result: TermId,
    /// The value of the result type, under the binders.
    pub result_ty: Value,
    /// The function type itself.
    pub pi: TermId,
    /// The level of the function type.
    pub level: LevelId,
    /// How many locals were in scope before the binders.
    pub outer: usize,
    /// The binders as locals, so that a caller can bring them back.
    pub locals: Vec<SignatureLocal>,
    /// Whether the function runs: an erased function and a tracked one hold
    /// no binder in the program (`lang.md` 1.2).
    pub runs: bool,
    /// Whether the function is tracked: it holds a binder declared `1` as a
    /// token (`lang.md` 1.2).
    pub tracked: bool,
}

/// What a walk over the text of a signature looks for: a binder of a
/// function, of a constructor or of a tuple type, by its bare name
/// (`lang.md` 2.3 and 2.13).
#[derive(Clone, Copy)]
struct Looking(Symbol);

impl Looking {
    /// The name a binder hides when it takes it.
    fn hidden_by(self) -> Symbol {
        self.0
    }
}

/// Which binders of a signature are implicit: the erased ones that a later
/// binder's type or the result mentions, not hidden by another binder of that
/// name (`lang.md` 2.3 and 2.13).
///
/// A caller that knows its result elaborates to a `Sort` clears every flag: a
/// type former has no implicit parameters.
pub fn implicit_binders(ast: &Ast, binders: &[AstBinder], result: Option<ExprId>) -> Vec<bool> {
    let mut flags = vec![false; binders.len()];
    for (at, binder) in binders.iter().enumerate() {
        if !erased_head(ast, binder.ty) {
            continue;
        }
        let looking = Looking(binder.name.sym);
        let mut hidden = false;
        let mut used = false;
        for later in binders.iter().skip(at.saturating_add(1)) {
            // The type of a binder stands before that binder's own name, so a
            // binder of the same name hides the one above it only afterwards.
            if mentions(ast, later.ty, looking, 0) {
                used = true;
                break;
            }
            if later.name.sym == binder.name.sym {
                hidden = true;
                break;
            }
        }
        if !used
            && !hidden
            && let Some(result) = result
        {
            used = mentions(ast, result, looking, 0);
        }
        if let Some(flag) = flags.get_mut(at) {
            *flag = used;
        }
    }
    flags
}

/// Whether the head of a binder's type makes it erased as the text reads:
/// `0 T`, or a sort. Only [`implicit_binders`] reads the text this way.
fn erased_head(ast: &Ast, ty: ExprId) -> bool {
    match *ast.expr(ty) {
        Expr::Type => true,
        Expr::Marked { mark, inner } => {
            mark == AstMark::Zero || matches!(ast.expr(inner), Expr::Type)
        }
        _ => false,
    }
}

/// A function type, or a function with a body.
pub fn infer_function(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
) -> Elab<(TermId, Value)> {
    infer_function_of_class(ctx, expr, id, self_as, PiClass::Computed)
}

/// The same, with the class written before `function`: `0 function` is
/// `PiClass::Zero` (`lang.md` 2.5). `expr` is the whole expression, the mark
/// included, which is what a top-level definition's value is.
pub fn infer_function_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
    written: PiClass,
) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(body) = data.body else {
        let signature = signature_of_class(ctx, expr, id, written)?;
        ctx.truncate_locals(signature.outer);
        return Ok((signature.pi, Value::Sort(signature.level, SortClass::Any)));
    };
    // A function that calls itself, by `self` or by its label, has a self
    // name; one that is not the definition being elaborated makes a `Fix`.
    let recursive = calls_itself(ctx, &data, body);
    // One that the structural check refused takes a fuel the checker makes
    // (`lang.md` 2.14).
    if recursive && ctx.is_fuelled(expr) {
        let local = self_as == SelfAs::Local;
        return crate::loops::function_with_fuel(ctx, expr, id, local, written);
    }
    if recursive && self_as == SelfAs::Local {
        return fix::infer_fix(ctx, expr, id);
    }
    let origin = ctx.origin_of_expr(expr);
    let signature = signature_of_class(ctx, expr, id, written)?;
    let outer = signature.outer;
    // The type is closed at the top level, and the self name stands before the
    // binders, so they go away while the global is declared.
    ctx.truncate_locals(outer);
    let pi_value = ctx.eval(signature.pi)?;
    // A function with a signature is a function with a declared type
    // (`lang.md` 2.5), and a definition that fails keeps its declared type, so
    // the ones that mention it are still checked (`lang.md` section 8). The
    // global is declared before the body for that, once nothing in the
    // signature waits for the body to be solved.
    if self_as == SelfAs::Definition
        && !recursive
        && has_unsolved_meta(ctx.cx(), signature.pi).is_none()
    {
        let depth = ctx.depth();
        let pi = zonk(ctx.cx_mut(), depth, signature.pi)?;
        self_global(ctx, pi)?;
    }
    if recursive {
        let global = self_global(ctx, signature.pi)?;
        let text = match data.label {
            Some(label) => ctx.name(label.sym),
            None => ctx.no_name(),
        };
        ctx.push_self_function(
            data.label.map(|label| label.sym),
            text,
            pi_value.clone(),
            SelfFunction::Definition(global),
        );
    }
    let ran = ctx.set_body_runs(signature.runs);
    // The body of a function whose result is `const U` is run by the
    // checker and by nothing else (`lang.md` 2.15).
    let checker_runs = data.result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    });
    let checker_ran = ctx.set_checker_body(checker_runs || ctx.checker_body());
    let around = ctx.enter_body(signature.tracked);
    let first_parameter = ctx.locals_len();
    open_signature(ctx, &signature);
    let result_ty = signature.result_ty.clone();
    // A function's body runs where it is called: nothing changed around it
    // is unbound in it, and nothing it changes is unbound after it.
    let saved = ctx.stale_now();
    ctx.set_stale(Vec::new());
    // A parameter whose address the body takes is a cell from the start of
    // the body (`lang.md` 2.10).
    let nodes = [lus_syntax::ast::NodeId::Expr(body)];
    let is_main = self_as == SelfAs::Definition && signature.runs && defines_main(ctx);
    let root = match is_main {
        true => ctx.cx().signature().builtins().first_root,
        false => None,
    };
    // What `main` holds from its first statement: the `RootMask` of the
    // first thread, then the access to each cell of static memory, then
    // the `Device` of each declared value (`lang.md` 4.2).
    let mut held = |ctx: &mut Ctx| match is_main {
        true => crate::statics::under_accesses(ctx, origin, &mut |ctx| {
            crate::devices::under_devices(ctx, origin, &mut |ctx| check(ctx, body, &result_ty))
        }),
        false => check(ctx, body, &result_ty),
    };
    let body =
        crate::memory::with_cells(
            ctx,
            first_parameter,
            &nodes,
            body,
            origin,
            &mut |ctx| match root {
                Some(root) => under_first_root(ctx, root, origin, &mut held),
                None => held(ctx),
            },
        );
    ctx.set_stale(saved);
    ctx.leave_body(around);
    ctx.set_body_runs(ran);
    ctx.set_checker_body(checker_ran);
    // What the value of the body read leaves no statement after it to bind.
    ctx.take_rebinds(0);
    let body = body?;
    ctx.truncate_locals(outer);
    let term = ctx.add(Term::Lam(signature.telescope, body), origin);
    Ok((term, pi_value))
}

/// Whether the definition being elaborated is `main`, which holds the
/// tokens of `lang.md` 4.2 from its first statement.
fn defines_main(ctx: &Ctx) -> bool {
    ctx.definition()
        .is_some_and(|definition| ctx.text(definition.sym) == "main")
}

/// The body of `main`, with the `RootMask` of the first thread in scope from
/// its first statement, with no name (`lang.md` 4.8): a binding around the
/// body, which the search finds by its type.
fn under_first_root(
    ctx: &mut Ctx,
    root: GlobalId,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some(ty) = ctx.cx().signature().global(root).map(|decl| decl.ty) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let ty_value = ctx.eval_in(&Env::empty(), ty)?;
    let value = ctx.add(Term::Global(root), origin);
    let name = ctx.made_name("root");
    let outer = ctx.locals_len();
    ctx.push_bound(None, name, ty_value, None);
    let body = body(ctx);
    ctx.truncate_locals(outer);
    let body = body?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        value,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Elaborates the binders and the result of a `function`, and leaves the
/// binders in scope. Every type is elaborated in an erased position, and each
/// one is a type at a level of its own, at most the level of the whole
/// (`lang.md` 1.4).
pub fn signature(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<FunctionSignature> {
    signature_of_class(ctx, expr, id, PiClass::Computed)
}

/// The same, with the class written before `function`. The roles of the
/// binders follow the class of the function type (`lang.md` 2.3 and 2.5).
pub fn signature_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    written: PiClass,
) -> Elab<FunctionSignature> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let list = ctx.binders(data.params);
    let outer = ctx.locals_len();
    let around = ctx.env().clone();
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    // The binders are no part of a result that is being read around them.
    let outside = ctx.set_parameters(None);
    let made = binders_and_result(ctx, expr, &list, data.result, level, written);
    ctx.set_parameters(outside);
    ctx.set_position(was);
    let (mut binders, entries, locals, result, result_ty, class, pending, hidden) = made?;
    let callee = match class {
        PiClass::Zero => Callee::Erased,
        // A tracked function is a counted callee, as one that runs is
        // (`lang.md` 2.3).
        PiClass::Runs | PiClass::Tracked => Callee::Runtime,
        // A function runs by its result or by a binder declared used once
        // (`lang.md` 1.2), which the class of its type says. The roles are
        // no part of that class, so the type is read once before it has
        // them.
        PiClass::Computed => match roles::class_here(ctx, &result_ty)? {
            Class4::Zero => {
                let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
                let pi = ctx.add(Term::Pi(telescope, result, class), origin);
                let value = ctx.eval_in(&around, pi)?;
                Callee::of_class(roles::class_here(ctx, &value)?)
            }
            other => Callee::of_class(other),
        },
    };
    let found = roles::findable(ctx, &binders, &[result]);
    roles::assign(ctx, callee, &mut binders, &entries, &found)?;
    // A hidden binder is always left out: the call finds it.
    for at in hidden {
        if let Some(binder) = binders.get_mut(at) {
            binder.role = Role::Implicit;
            binder.implicit = true;
        }
    }
    // In a function the checker runs, `const T` at the head of a binder's
    // type makes a binder of that function and no key (`lang.md` 2.15): a
    // call writes it by name, as it writes any binder that runs. What it is
    // given is still closed and computed.
    let checker_runs = data.result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    });
    if checker_runs && callee == Callee::Runtime && pending.is_none() {
        // Each binder of it declared `1` or `*` is a `const` (LUS2033).
        for ((binder, entry), written) in binders.iter().zip(&entries).zip(&list) {
            let in_program = matches!(entry.class, Class4::One | Class4::Many | Class4::Unknown);
            if in_program && !binder.key {
                let function = ctx
                    .definition()
                    .map(|definition| ctx.text(definition.sym).to_string())
                    .unwrap_or_else(|| "this function".to_string());
                let name = ctx.text(written.name.sym).to_string();
                return Err(crate::checker_call::runtime_binder(
                    ctx, &function, &name, written.ty,
                ));
            }
        }
    }
    if checker_runs && callee == Callee::Runtime {
        for (binder, entry) in binders.iter_mut().zip(&entries) {
            if binder.key && binder.role == Role::Implicit && entry.class != Class4::Zero {
                binder.role = Role::Named;
                binder.implicit = false;
            }
        }
    }
    if let Some(error) = pending {
        return Err(error);
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let pi = ctx.add(Term::Pi(telescope, result, class), origin);
    Ok(FunctionSignature {
        telescope,
        result,
        result_ty,
        pi,
        level,
        outer,
        locals,
        runs: callee == Callee::Runtime && class != PiClass::Tracked,
        tracked: class == PiClass::Tracked,
    })
}

/// What [`binders_and_result`] gives: the binders, what their roles are read
/// from, the binders as locals, the result and its value, the class of the
/// function type, the first error of a default and the hidden binders.
type Signed = (
    Vec<Binder>,
    Vec<Entry>,
    Vec<SignatureLocal>,
    TermId,
    Value,
    PiClass,
    Option<ElabError>,
    Vec<usize>,
);

/// The binders of a signature, each pushed as it is read, and the result.
fn binders_and_result(
    ctx: &mut Ctx,
    expr: ExprId,
    list: &[AstBinder],
    written_result: Option<ExprId>,
    level: LevelId,
    written: PiClass,
) -> Elab<Signed> {
    let origin = ctx.origin_of_expr(expr);
    let from = ctx.locals_len();
    let mut binders = Vec::with_capacity(list.len());
    let mut entries = Vec::with_capacity(list.len());
    let mut locals = Vec::with_capacity(list.len());
    let mut pending = None;
    let mut hidden = Vec::new();
    for binder in list {
        // Each `_` in the place of an argument of the parameter's type is a
        // binder with no name in front of the parameter, which the call
        // finds by unification (`lang.md` 2.3).
        let made = elab_binder_naming(ctx, binder, Some(level), &mut |_, nameless, ty| {
            hidden.push(binders.len());
            locals.push(SignatureLocal {
                sym: None,
                name: nameless.name,
                ty: ty.clone(),
                mark: Mark::Erased,
            });
            binders.push(nameless);
            entries.push(Entry {
                class: lus_core::class::Class4::Zero,
                default_at: None,
                ty,
            });
        });
        let mut made = made?;
        pending = pending.or(made.pending.take());
        let name = made.binder.name;
        let mark = made.mark();
        ctx.push_bound(Some(binder.name.sym), name, made.value.clone(), Some(mark));
        locals.push(SignatureLocal {
            sym: Some(binder.name.sym),
            name,
            ty: made.value.clone(),
            mark,
        });
        binders.push(made.binder);
        entries.push(made.entry);
    }
    let of_result = ctx.fresh_level();
    // A bare entry of the result names one of the parameters, which stand
    // from here among the locals (`lang.md` 2.5).
    let around = ctx.set_parameters(Some((from, ctx.locals_len())));
    let result = result_type(ctx, expr, written_result, of_result);
    ctx.set_parameters(around);
    let result = result?;
    ctx.level_le(of_result, level, origin)?;
    let result_ty = ctx.eval(result)?;
    Ok((
        binders, entries, locals, result, result_ty, written, pending, hidden,
    ))
}

/// The result of a signature, with its binders in scope.
fn result_type(
    ctx: &mut Ctx,
    expr: ExprId,
    written_result: Option<ExprId>,
    of_result: LevelId,
) -> Elab<TermId> {
    match written_result {
        // `const U` at the head of a result says the function runs in the
        // checker; the type of what it gives is `U` (`lang.md` 2.15).
        Some(written) => {
            let written = match ctx.ast() {
                Some(ast) => under_const(ast, written).unwrap_or(written),
                None => written,
            };
            check(ctx, written, &Value::Sort(of_result, SortClass::Any))
        }
        // A function with no `->` has no value: its result is `Unit`
        // (`lang.md` 2.5).
        None => unit_type(ctx, expr),
    }
}

/// Brings the binders of a signature back into scope, as they were.
pub fn open_signature(ctx: &mut Ctx, signature: &FunctionSignature) {
    // A key is closed inside the body (`lang.md` 2.15), so the local keeps
    // what the binder says.
    let keys: Vec<bool> = ctx
        .cx()
        .store()
        .telescope(signature.telescope)
        .map(|binders| binders.iter().map(|binder| binder.key).collect())
        .unwrap_or_default();
    for (at, local) in signature.locals.iter().enumerate() {
        let level = ctx.push_bound(local.sym, local.name, local.ty.clone(), Some(local.mark));
        if keys.get(at).copied().unwrap_or(false) {
            ctx.set_key(level);
        }
    }
}

// ---- the prefixes of a binder's type ----------------------------------------

/// What the words at the head of a binder's type say, in the order they
/// stand: a mark, then `const` (`lang.md` 2.1).
#[derive(Clone, Copy, Debug)]
pub struct Prefix {
    /// The mark and the expression it heads, when one is written. A mark
    /// before `Type`, `type`, `function` or a tuple type with `0` is part of
    /// that type and no mark of the binder.
    pub mark: Option<(AstMark, ExprId)>,
    /// `const`, which makes the binder a key, with the expression it heads.
    pub key: Option<ExprId>,
    /// The type to elaborate.
    pub ty: ExprId,
}

/// Reads the prefixes at the head of a binder's type. The parser keeps them
/// in order, each at most once (`lang.md` 2.1).
pub fn read_prefix(ast: &Ast, ty: ExprId) -> Prefix {
    let mut prefix = Prefix {
        mark: None,
        key: None,
        ty,
    };
    if let Expr::Marked { mark, inner } = *ast.expr(ty)
        && !is_class_form(ast, mark, inner)
    {
        prefix.mark = Some((mark, ty));
        prefix.ty = inner;
    }
    // `const T` at the head is a key, and `const Type` is `Type`, whose
    // binder is a key without the word (`lang.md` 2.15).
    if let Some(inner) = under_const(ast, prefix.ty) {
        if !matches!(ast.expr(inner), Expr::Type) {
            prefix.key = Some(prefix.ty);
        }
        prefix.ty = inner;
    }
    prefix
}

/// The type `T` of a written `const T`, and `None` for a type written with
/// no `const` at its head (`lang.md` 2.15).
///
/// It is asked where a type is written, so the `const` there stands before a
/// type: the type of its computed values, and never a computation.
pub fn under_const(ast: &Ast, written: ExprId) -> Option<ExprId> {
    match *ast.expr(written) {
        Expr::Const(inner) => Some(inner),
        _ => None,
    }
}

/// Whether an expression is `const Type`, which is `Type` (`lang.md` 2.15).
pub fn is_const_of_type(ast: &Ast, expr: ExprId) -> bool {
    under_const(ast, expr).is_some_and(|inner| matches!(ast.expr(inner), Expr::Type))
}

/// Whether a written type is a function whose result is `const U`, which
/// runs in the checker at every call (`lang.md` 2.15). A class written before
/// `function` is looked through.
pub fn result_is_const(ast: &Ast, written: ExprId) -> bool {
    let mut at = written;
    while let Expr::Marked { inner, .. } = *ast.expr(at) {
        at = inner;
    }
    let Expr::Function(id) = *ast.expr(at) else {
        return false;
    };
    ast.function(id)
        .and_then(|data| data.result)
        .is_some_and(|result| under_const(ast, result).is_some())
}

/// Whether a mark stands on a form whose class it declares: `c Type`,
/// `c type`, `c function` and `0 (a: T, ...)` (`lang.md` 4.6). `c const
/// Type` is `c Type` (`lang.md` 2.15).
pub fn is_class_form(ast: &Ast, mark: AstMark, inner: ExprId) -> bool {
    match ast.expr(inner) {
        Expr::Type | Expr::TypeDef(_) | Expr::Function(_) => true,
        Expr::TupleType(_) => mark == AstMark::Zero,
        _ => is_const_of_type(ast, inner),
    }
}

/// One binder elaborated: the core binder, with no role yet, and what its
/// role is read from.
pub struct MadeBinder {
    /// The binder. Its role is given once the class of the callee is known.
    pub binder: Binder,
    /// Its type, as a value.
    pub value: Value,
    /// What its role is read from.
    pub entry: Entry,
    /// The error its default gave, which waits for the role: a default on a
    /// binder the call cannot leave out is that error first (`lang.md` 2.3).
    pub pending: Option<ElabError>,
}

impl MadeBinder {
    /// The mark the context keeps for the binder: what is written on it. The
    /// type of an unknown made under the binder carries it, and a written
    /// `1` stands only on a type of class `*` (`lang.md` 1.2), so the class
    /// itself is never put there.
    pub fn mark(&self) -> Mark {
        self.binder.written.to_mark()
    }
}

/// Elaborates one binder of a signature, a constructor, a `type` or a tuple
/// type: its prefixes, its type, its default. The binders before it are in
/// scope and it is not pushed. `within` is the level of the whole, which the
/// binder's type is at most.
pub fn elab_binder(
    ctx: &mut Ctx,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<MadeBinder> {
    let mut made = elab_binder_waiting(ctx, written, within)?;
    match made.pending.take() {
        Some(error) => Err(error),
        None => Ok(made),
    }
}

/// The same, with the error of the default kept in [`MadeBinder::pending`]
/// for the caller to give once the roles are known.
pub fn elab_binder_waiting(
    ctx: &mut Ctx,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<MadeBinder> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    // A bare entry of the tuple type of a result has the type of the
    // parameter of its name (`lang.md` 2.5).
    if let Expr::Given = ast.expr(written.ty) {
        return given_binder(ctx, written, within);
    }
    let prefix = read_prefix(ast, written.ty);
    before_the_type(ctx, &prefix)?;
    let here = ctx.origin_of_expr(written.ty);
    let of_binder = ctx.fresh_level();
    let ty = check(ctx, prefix.ty, &Value::Sort(of_binder, SortClass::Any))?;
    if let Some(level) = within {
        ctx.level_le(of_binder, level, here)?;
    }
    let value = ctx.eval(ty)?;
    let class = roles::class_here(ctx, &value)?;
    let written_mark = mark_on(ctx, &prefix, &value, class)?;
    let (default, default_at, pending) = match written.default {
        Some(default) => {
            let at = Some(ctx.expr_loc(default));
            let locals = ctx.locals_len();
            let position = ctx.position();
            match elab_default(ctx, default, &value) {
                Ok(term) => (Some(term), at, None),
                Err(error) => {
                    // What the failed default left in scope goes, so the
                    // binders after it are read where they stand.
                    ctx.truncate_locals(locals);
                    ctx.set_position(position);
                    (None, at, Some(error))
                }
            }
        }
        None => (None, None, None),
    };
    let name = ctx.name(written.name.sym);
    let binder = Binder {
        name,
        ty,
        written: written_mark,
        implicit: false,
        role: Role::Positional,
        key: prefix.key.is_some(),
        default,
    };
    Ok(MadeBinder {
        binder,
        value: value.clone(),
        entry: Entry {
            class: roles::effective(written_mark, class),
            default_at,
            ty: value,
        },
        pending,
    })
}

/// The same, where `_` in the place of an argument of the binder's type is
/// a binder with no name, new at each occurrence (`lang.md` 2.3): each one is
/// brought into scope in front of the binder, erased, and handed to
/// `nameless` with its type, and the `_` is that variable.
///
/// The type of a `_` is the type its place asks for, which is known only
/// once the type around it is read. So the binder's type is read once for
/// each `_`, to hear that type, and taken back; then once more with every
/// `_` bound. A type that names an unknown, or a variable the type itself
/// binds, is no type a binder in front can have.
pub fn elab_binder_naming(
    ctx: &mut Ctx,
    written: &AstBinder,
    within: Option<LevelId>,
    nameless: &mut dyn FnMut(&mut Ctx, Binder, Value),
) -> Elab<MadeBinder> {
    let holes = match ctx.ast() {
        Some(ast) => {
            let mut found = Vec::new();
            argument_holes(ast, written.ty, &mut found, 0);
            found
        }
        None => Vec::new(),
    };
    let mut bound: Vec<ExprId> = Vec::with_capacity(holes.len());
    let mut failed = None;
    for hole in &holes {
        let depth = ctx.depth();
        let checkpoint = ctx.checkpoint();
        let wanted = ctx.want_types(&[*hole]);
        let read = elab_binder_waiting(ctx, written, within);
        let heard = ctx.heard_types(&[*hole], wanted);
        let ty = match heard.first() {
            Some((_, ty)) => crate::block::settled(ctx, ty, depth, 0),
            None => Ok(None),
        };
        ctx.rewind(checkpoint);
        let ty = match (read, ty) {
            (Err(error), _) | (_, Err(error)) => {
                failed = Some(error);
                break;
            }
            (Ok(_), Ok(Some(ty))) => ty,
            (Ok(_), Ok(None)) => {
                failed = Some(ElabError::cannot_infer(
                    ctx.expr_loc(*hole),
                    "the type of this `_` is not known where its binder would stand: declare a binder with a name",
                ));
                break;
            }
        };
        let term = ctx.quote(&ty)?;
        let name = ctx.no_name();
        let level = ctx.push_bound(None, name, ty.clone(), Some(Mark::Erased));
        ctx.set_bound_part(*hole, Some((level, ty.clone())));
        bound.push(*hole);
        nameless(
            ctx,
            Binder {
                name,
                ty: term,
                written: Written::Ghost,
                implicit: true,
                role: Role::Implicit,
                key: false,
                default: None,
            },
            ty,
        );
    }
    let made = match failed {
        Some(error) => Err(error),
        None => elab_binder_waiting(ctx, written, within),
    };
    for hole in bound {
        ctx.set_bound_part(hole, None);
    }
    made
}

/// The `_` that stand in the place of an argument in a written type, in the
/// order they are written, through the arguments of the calls it is made
/// of. A function type, a tuple type, a `type` and a block bind names of
/// their own, so the walk stops there.
fn argument_holes(ast: &Ast, expr: ExprId, found: &mut Vec<ExprId>, depth: u32) {
    if depth >= MAX_WALK {
        return;
    }
    let next = depth.saturating_add(1);
    match *ast.expr(expr) {
        Expr::Marked { inner, .. } | Expr::Const(inner) => {
            argument_holes(ast, inner, found, next);
        }
        Expr::Call { args, .. } => {
            for arg in ast.args(args) {
                match ast.expr(arg.value) {
                    Expr::Hole => found.push(arg.value),
                    _ => argument_holes(ast, arg.value, found, next),
                }
            }
        }
        _ => {}
    }
}

/// A bare entry of the tuple type of a result, `read` in `-> (got: T,
/// read)`: a field of that name with the type and the mark of the parameter
/// of that name (`lang.md` 2.5). A parameter stands among the locals where
/// the signature said its parameters do, so a field of the tuple is none. A
/// name that is no parameter is LUS2036.
fn given_binder(ctx: &mut Ctx, written: &AstBinder, within: Option<LevelId>) -> Elab<MadeBinder> {
    let sym = written.name.sym;
    let parameter = ctx.parameters().and_then(|(from, to)| {
        ctx.locals()
            .get(from..to)?
            .iter()
            .rev()
            .find(|local| local.sym == Some(sym) && local.kind.binds())
            .cloned()
    });
    let Some(parameter) = parameter else {
        let text = ctx.text(sym).to_string();
        let loc = ctx.loc_of_span(written.name.span);
        return Err(no_such_parameter(loc, &text));
    };
    let value = parameter.ty.clone();
    let ty = ctx.quote(&value)?;
    // The field is a type at the level of the parameter's, which is at most
    // the level of the whole (`lang.md` 1.4).
    if let Some(level) = within {
        let origin = ctx.origin_of_span(written.name.span);
        let depth = ctx.depth();
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let zonked = zonk(cx, depth, ty)?;
        let sort = lus_core::check::typing::type_of(cx, levels, &mut locals, zonked)?;
        if let Value::Sort(of_field, _) = ctx.force(&sort)? {
            ctx.level_le(of_field, level, origin)?;
        }
    }
    let written_mark = match parameter.mark {
        Some(mark) => Written::from_mark(mark),
        None => Written::None,
    };
    let class = roles::class_here(ctx, &value)?;
    Ok(MadeBinder {
        binder: Binder {
            name: ctx.name(sym),
            ty,
            written: written_mark,
            implicit: false,
            role: Role::Positional,
            key: false,
            default: None,
        },
        value: value.clone(),
        entry: Entry {
            class: roles::effective(written_mark, class),
            default_at: None,
            ty: value,
        },
        pending: None,
    })
}

/// LUS2036: a bare entry of a result that names no parameter of the
/// function (`lang.md` 2.5).
fn no_such_parameter(loc: lus_diag::span::Loc, text: &str) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::TUPLE_VALUE_WHERE_A_TYPE_IS_EXPECTED,
            loc,
            format!(
                "`{text}` is no parameter of this function: a bare entry of a result gives a parameter back, and any other field is `{text}: T`"
            ),
        )
        .with_data("name", Data::str(text)),
    )
}

/// LUS2036 for the type of a bare entry read where no binder of a result
/// stands. The parser writes one only as the type of such a binder
/// (`lang.md` 2.1), so no source reaches this.
pub fn bare_entry_out_of_place(ctx: &Ctx, expr: ExprId) -> ElabError {
    let loc = ctx.expr_loc(expr);
    let text = ctx
        .session()
        .sources
        .text(loc.file)
        .get(loc.span.start as usize..loc.span.end as usize)
        .unwrap_or("")
        .to_string();
    no_such_parameter(loc, &text)
}

/// The declared type of a binding, of a block or of the top level, and the
/// mark written at its head (`lang.md` 1.2): `x: 0 Option(Heap) = e;` is a
/// ghost, `1` before a type of class `*` counts the value once, and `*` fits
/// no type of a value. A mark inside the type is the type's own and is
/// elaborated with it.
///
/// `const T` at the head is the type of a computed `T` (`lang.md` 2.15): the
/// binding has the type `T`, and its value is one the checker computes. Here
/// that is a value written `const e` or a value form as it is written; a
/// closed term of another shape is not built.
pub fn binding_type(ctx: &mut Ctx, declared: ExprId) -> Elab<(TermId, Written)> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut prefix = match *ast.expr(declared) {
        Expr::Marked { mark, inner } if !is_class_form(ast, mark, inner) => Prefix {
            mark: Some((mark, declared)),
            key: None,
            ty: inner,
        },
        _ => Prefix {
            mark: None,
            key: None,
            ty: declared,
        },
    };
    if let Some(inner) = under_const(ast, prefix.ty) {
        let computed = matches!(ast.expr(inner), Expr::Type)
            || value_of_binding(ast, declared).is_some_and(|value| {
                matches!(ast.expr(value), Expr::Const(_))
                    || crate::expr::written_value_form(ctx, value)
            });
        if !computed {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(prefix.ty),
                "a binding of type `const T` whose value is neither written `const e` nor a value form",
            ));
        }
        prefix.ty = inner;
    }
    before_the_type(ctx, &prefix)?;
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let ty = check(ctx, prefix.ty, &Value::Sort(level, SortClass::Any));
    ctx.set_position(was);
    let ty = ty?;
    if prefix.mark.is_none() {
        return Ok((ty, Written::None));
    }
    let value = ctx.eval(ty)?;
    let class = roles::class_here(ctx, &value)?;
    let written = mark_on(ctx, &prefix, &value, class)?;
    Ok((ty, written))
}

/// The value of the binding whose declared type is this expression, when it
/// has one: the tree keeps no way up from a type to its statement, so the
/// statements are walked.
fn value_of_binding(ast: &Ast, declared: ExprId) -> Option<ExprId> {
    let mut todo: Vec<NodeId> = ast
        .stmt_list(ast.top)
        .iter()
        .map(|stmt| NodeId::Stmt(*stmt))
        .collect();
    while let Some(node) = todo.pop() {
        if let NodeId::Stmt(stmt) = node {
            match *ast.stmt(stmt) {
                Stmt::Let {
                    ty: Some(ty),
                    value,
                    ..
                } if ty == declared => return Some(value),
                Stmt::Def {
                    ty: Some(ty),
                    value,
                    ..
                } if ty == declared => return value,
                _ => {}
            }
        }
        todo.extend(ast.children(node));
    }
    None
}

/// The errors of the prefixes that the type itself has no part in
/// (`lang.md` 1.2 and 2.15): a mark on a tuple type and a mark on a key.
fn before_the_type(ctx: &mut Ctx, prefix: &Prefix) -> Elab<()> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some((mark, at)) = prefix.mark else {
        return Ok(());
    };
    // `0 (a: T, ...)` is part of the tuple type and never reaches here.
    // `tracked` holds a tuple out of the program as it holds any type, by
    // the class of the tuple (`lang.md` 1.2). Any other mark before a tuple
    // type is refused (`lang.md` 2.13).
    if prefix.key.is_none()
        && mark != AstMark::Tracked
        && matches!(ast.expr(prefix.ty), Expr::TupleType(_))
    {
        return Err(plain_prefix_error(ctx, at, crate::expr::TUPLE_CLASS));
    }
    if prefix.key.is_some() && mark == AstMark::Zero {
        return Err(plain_prefix_error(
            ctx,
            at,
            "a key is erased at the call already: the `0` says nothing",
        ));
    }
    Ok(())
}

/// What the mark at the head of a binder's type writes, once the class of
/// the type is known (the table of `lang.md` 1.2): `0` fits every type but one
/// of class `0` with no field that may be used once, `1`
/// fits a type of class `*`, `tracked` fits a type of class `1` and a
/// `0 type` whose fields may be used once, and `*` fits no type but `Type`
/// and `type`. A type of a class not known takes `1` and `tracked`.
pub fn mark_on(ctx: &mut Ctx, prefix: &Prefix, ty: &Value, class: Class4) -> Elab<Written> {
    let Some((mark, at)) = prefix.mark else {
        return Ok(Written::None);
    };
    match mark {
        AstMark::Zero => match class {
            // A `0 type` whose fields may be used once is held `tracked` by a
            // binder of a tracked value: there the `0` says that the binder
            // holds no token (`lang.md` 2.4).
            Class4::Zero if !roles::held_once(ctx, ty)? => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "the `0` says nothing: the type holds nothing to erase",
            )),
            _ => Ok(Written::Ghost),
        },
        AstMark::One => match class {
            // A type whose class is not known counts as `1`, and at an
            // instance of class `*` the mark consumes it once.
            Class4::Many | Class4::Unknown => Ok(Written::Once),
            Class4::Tracked => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "a token is not in the program, and it is used once already",
            )),
            // What a sort says a class counts as is not known: the mark is
            // checked at each instance.
            Class4::One if !roles::known_once(ctx, ty)? => Ok(Written::Once),
            Class4::One => Err(prefix_error(ctx, at, ty, class, "the `1` says nothing")),
            Class4::Zero => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "an erased value is never used once",
            )),
        },
        AstMark::Tracked => match class {
            Class4::One | Class4::Unknown => Ok(Written::Tracked),
            Class4::Many => {
                let names = ctx.names();
                let text = ctx.show(ty, &names);
                let why = format!(
                    "a copyable value out of the program is only mentioned: write `0 {text}`"
                );
                Err(prefix_error(ctx, at, ty, class, &why))
            }
            // A type that counts as `tracked` is of a class not known: the
            // mark is read at each instance.
            Class4::Tracked if !roles::known_once(ctx, ty)? => Ok(Written::Tracked),
            Class4::Tracked => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "the `tracked` says nothing",
            )),
            // A `0 type` sets the class a binder has with nothing written,
            // and held `tracked` its fields are held as their own classes
            // say (`lang.md` 2.4).
            Class4::Zero if roles::held_once(ctx, ty)? => Ok(Written::Tracked),
            Class4::Zero => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "the `tracked` says nothing: no field of an erased value is used once",
            )),
        },
        AstMark::Many => {
            let why = if class == Class4::Many {
                "the `*` says nothing"
            } else {
                "a type is `*` by itself or cannot be"
            };
            Err(prefix_error(ctx, at, ty, class, why))
        }
    }
}

/// LUS2018 on a prefix and the type it stands on, with the class of that
/// type (`lang.md` 4.6).
fn prefix_error(ctx: &mut Ctx, at: ExprId, ty: &Value, class: Class4, why: &str) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.expr_loc(at);
    let class = roles::class_text(class);
    ElabError::of(
        Diagnostic::new(
            codes::PREFIX_DOES_NOT_FIT,
            loc,
            format!("this prefix does not fit `{text}`, of class `{class}`: {why}"),
        )
        .with_data("type", Data::str(text))
        .with_data("class", Data::str(class)),
    )
}

/// LUS2018 on a prefix whatever the type: the reason says it all.
pub fn plain_prefix_error(ctx: &Ctx, at: ExprId, why: &str) -> ElabError {
    let loc = ctx.expr_loc(at);
    ElabError::of(
        Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, loc, why.to_string())
            .with_data("reason", Data::str(why)),
    )
}

/// A default, elaborated under the binders before it (`lang.md` 2.3). Its
/// type is inferred and not checked against the binder's: the binder's type
/// may mention binders a call gives, and each call checks the default at its
/// own instance. A form that takes its type from where it stands is checked
/// against the binder's type, which is the only type there is for it; and an
/// inferred type that an unknown still leaves open meets the binder's type,
/// which is what fixes it.
fn elab_default(ctx: &mut Ctx, default: ExprId, ty: &Value) -> Elab<TermId> {
    if takes_its_type(ctx, default) {
        return check(ctx, default, ty);
    }
    let (term, found) = crate::expr::infer(ctx, default)?;
    let quoted = ctx.quote(&found)?;
    if has_unsolved_meta(ctx.cx(), quoted).is_some() {
        let origin = ctx.origin_of_expr(default);
        ctx.unify(origin, &found, ty)?;
    }
    Ok(term)
}

/// Whether an expression has no type of its own (`lang.md` 2.3).
fn takes_its_type(ctx: &Ctx, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Lambda { .. }
        | Expr::Tuple(_)
        | Expr::Ctor(_) => true,
        Expr::Call { head, .. } => matches!(ctx.expr(head), Expr::Ctor(_)),
        _ => false,
    }
}

/// The `Unit` of the prelude, the result of a function with no value
/// (`lang.md` 2.5).
pub fn unit_type(ctx: &mut Ctx, expr: ExprId) -> Elab<TermId> {
    let (unit, _) = crate::block::unit_of(ctx, ctx.expr_loc(expr))?;
    let origin = ctx.origin_of_expr(expr);
    Ok(ctx.add(Term::TypeCon(unit), origin))
}

/// Whether a function calls itself: it has a label, or its body writes
/// `self` outside any function or `loop` of its own (`lang.md` 2.1).
pub fn calls_itself(ctx: &Ctx, data: &FunctionData, body: ExprId) -> bool {
    data.label.is_some() || ctx.ast().is_some_and(|ast| mentions_self(ast, body, 0))
}

/// Whether `self` stands in an expression and means the function around it:
/// a nested function with a body, and the body of a `loop`, bind a `self` of
/// their own. The first values of a loop's state stand outside the loop.
pub fn mentions_self(ast: &Ast, expr: ExprId, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let next = depth.saturating_add(1);
    match *ast.expr(expr) {
        Expr::SelfFn => true,
        Expr::Function(id) if ast.function(id).is_some_and(|data| data.body.is_some()) => false,
        Expr::Loop(id) => ast.loop_data(id).is_some_and(|data| {
            ast.loop_states(data.states).iter().any(|state| {
                state
                    .start
                    .is_some_and(|start| mentions_self(ast, start, next))
            })
        }),
        _ => ast
            .children(NodeId::Expr(expr))
            .any(|child| node_mentions_self(ast, child, next)),
    }
}

/// The same walk on a node that may be no expression: a statement, a
/// pattern, an argument, a branch.
fn node_mentions_self(ast: &Ast, node: NodeId, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    match node {
        NodeId::Expr(expr) => mentions_self(ast, expr, depth),
        _ => ast
            .children(node)
            .any(|child| node_mentions_self(ast, child, depth.saturating_add(1))),
    }
}

/// The global the self name of a top-level definition stands for. A definition
/// with a declared type has one already; one with none takes the function's
/// own type.
fn self_global(ctx: &mut Ctx, pi: TermId) -> Elab<GlobalId> {
    let Some(definition) = ctx.definition().copied() else {
        // A self name outside a definition cannot happen: `top.rs` is the only
        // caller that asks for `SelfAs::Definition`.
        return Err(ElabError::Core(CoreError::BadId));
    };
    if let Some(global) = definition.global {
        return Ok(global);
    }
    let global = ctx.declare_global(
        Some(definition.item),
        GlobalDecl {
            name: definition.name,
            ty: pi,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
    ctx.set_definition_global(global);
    Ok(global)
}

// ---- the text of a signature ------------------------------------------------

/// Whether what is looked for occurs in the text of an expression, with
/// every binding form of the language hiding it inside its own scope.
fn mentions(ast: &Ast, expr: ExprId, looking: Looking, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let next = depth.saturating_add(1);
    let sym = looking.hidden_by();
    match *ast.expr(expr) {
        Expr::Name(name) => name.sym == sym,
        Expr::Path { base, .. } => mentions(ast, base, looking, next),
        Expr::Marked { inner, .. }
        | Expr::Const(inner)
        | Expr::Deref(inner)
        | Expr::AddressOf(inner) => mentions(ast, inner, looking, next),
        Expr::Index { base, index } => {
            mentions(ast, base, looking, next) || mentions(ast, index, looking, next)
        }
        Expr::Call { head, args } => {
            mentions(ast, head, looking, next)
                || ast
                    .args(args)
                    .iter()
                    .any(|arg| mentions(ast, arg.value, looking, next))
        }
        Expr::Tuple(elems) => ast
            .args(elems)
            .iter()
            .any(|arg| mentions(ast, arg.value, looking, next)),
        Expr::List(elems) => ast
            .expr_list(elems)
            .iter()
            .any(|elem| mentions(ast, *elem, looking, next)),
        Expr::Repeat { value, count } => {
            mentions(ast, value, looking, next) || mentions(ast, count, looking, next)
        }
        Expr::Binary { lhs, rhs, .. } => {
            mentions(ast, lhs, looking, next) || mentions(ast, rhs, looking, next)
        }
        Expr::Block { stmts, tail } => match statements(ast, ast.stmt_list(stmts), looking, next) {
            Scan::Found => true,
            Scan::Hidden => false,
            Scan::Nothing => tail.is_some_and(|tail| mentions(ast, tail, looking, next)),
        },
        Expr::Lambda { params, body } => {
            !binds_field_pats(ast, params, sym) && mentions(ast, body, looking, next)
        }
        Expr::Match {
            scrutinee,
            branches,
        } => {
            mentions(ast, scrutinee, looking, next)
                || ast
                    .branches(branches)
                    .iter()
                    .any(|branch| branch_mentions(ast, branch, looking, next))
        }
        Expr::Function(id) => {
            let Some(data) = ast.function(id) else {
                return false;
            };
            if data.label.map(|name| name.sym) == Some(sym) {
                return false;
            }
            match binders_mention(ast, ast.binders(data.params), looking, next) {
                Scan::Found => return true,
                Scan::Hidden => return false,
                Scan::Nothing => {}
            }
            data.result
                .is_some_and(|result| mentions(ast, result, looking, next))
                || data
                    .body
                    .is_some_and(|body| mentions(ast, body, looking, next))
        }
        Expr::TupleType(binders) => {
            binders_mention(ast, ast.binders(binders), looking, next) == Scan::Found
        }
        Expr::TypeDef(id) => {
            let Some(data) = ast.type_def(id) else {
                return false;
            };
            if data.label.map(|name| name.sym) == Some(sym) {
                return false;
            }
            match binders_mention(ast, ast.binders(data.params), looking, next) {
                Scan::Found => return true,
                Scan::Hidden => return false,
                Scan::Nothing => {}
            }
            ast.ctors(data.ctors)
                .iter()
                .any(|ctor| ctor_mentions(ast, ctor, looking, next))
        }
        Expr::Loop(id) => {
            let Some(data) = ast.loop_data(id) else {
                return false;
            };
            let mut hidden = data.label.map(|name| name.sym) == Some(sym);
            for state in ast.loop_states(data.states) {
                if !hidden
                    && (state.ty.is_some_and(|ty| mentions(ast, ty, looking, next))
                        || state
                            .start
                            .is_some_and(|start| mentions(ast, start, looking, next)))
                {
                    return true;
                }
                if state.name.sym == sym {
                    hidden = true;
                }
            }
            !hidden && mentions(ast, data.body, looking, next)
        }
        Expr::Error
        | Expr::Type
        | Expr::SelfFn
        | Expr::SelfType
        | Expr::Hole
        | Expr::Ctor(_)
        | Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Given
        | Expr::Str(_) => false,
    }
}

/// What a walk over a list of binders or statements found: the name, a
/// binder that hides it from there on, or neither.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scan {
    /// The name occurs.
    Found,
    /// A binder of the same name hides it from what follows.
    Hidden,
    /// Neither.
    Nothing,
}

/// The binders of a signature, left to right: the type and the default of a
/// binder stand before its own name, which hides the one looked for from
/// there on.
fn binders_mention(ast: &Ast, binders: &[AstBinder], looking: Looking, depth: u32) -> Scan {
    let sym = looking.hidden_by();
    for binder in binders {
        if mentions(ast, binder.ty, looking, depth)
            || binder
                .default
                .is_some_and(|default| mentions(ast, default, looking, depth))
        {
            return Scan::Found;
        }
        if binder.name.sym == sym {
            return Scan::Hidden;
        }
    }
    Scan::Nothing
}

/// The statements of a block, where a binding hides the name from there on.
fn statements(ast: &Ast, stmts: &[StmtId], looking: Looking, depth: u32) -> Scan {
    let sym = looking.hidden_by();
    for stmt in stmts {
        match *ast.stmt(*stmt) {
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => {
                if ty.is_some_and(|ty| mentions(ast, ty, looking, depth))
                    || mentions(ast, value, looking, depth)
                {
                    return Scan::Found;
                }
                if let Some(branches) = exits
                    && ast
                        .branches(branches)
                        .iter()
                        .any(|branch| branch_mentions(ast, branch, looking, depth))
                {
                    return Scan::Found;
                }
                if binds(ast, pat, sym) {
                    return Scan::Hidden;
                }
            }
            Stmt::Write { target, value }
                if mentions(ast, target, looking, depth)
                    || mentions(ast, value, looking, depth) =>
            {
                return Scan::Found;
            }
            Stmt::Expr(value) if mentions(ast, value, looking, depth) => return Scan::Found,
            _ => {}
        }
    }
    Scan::Nothing
}

/// One branch: its pattern hides the names it binds from its body.
fn branch_mentions(ast: &Ast, branch: &Branch, looking: Looking, depth: u32) -> bool {
    !binds(ast, branch.pat, looking.hidden_by()) && mentions(ast, branch.body, looking, depth)
}

/// One constructor of a `type`: its fields and its result.
fn ctor_mentions(ast: &Ast, ctor: &CtorDecl, looking: Looking, depth: u32) -> bool {
    match binders_mention(ast, ast.binders(ctor.fields), looking, depth) {
        Scan::Found => true,
        Scan::Hidden => false,
        Scan::Nothing => ctor.ty.is_some_and(|ty| mentions(ast, ty, looking, depth)),
    }
}

/// Whether a pattern binds the name.
fn binds(ast: &Ast, pat: PatId, sym: Symbol) -> bool {
    match *ast.pat(pat) {
        Pat::Name(name) => name.sym == sym,
        Pat::Ctor { fields, .. } => binds_field_pats(ast, fields, sym),
        Pat::Tuple(fields) => binds_field_pats(ast, fields, sym),
        Pat::As { pat, name } => name.sym == sym || binds(ast, pat, sym),
        Pat::Wildcard | Pat::Error => false,
    }
}

/// Whether any field of a pattern, or any parameter of a lambda, binds the
/// name.
fn binds_field_pats(ast: &Ast, fields: Range<FieldPat>, sym: Symbol) -> bool {
    ast.field_pats(fields)
        .iter()
        .any(|field| binds(ast, field.pat, sym))
}
