//! Function types and functions, and the roles of their binders
//! (`lang.md` 2.3).
//!
//! The roles are read off the declaration alone, never off what
//! unification found, so a call is written the same way wherever it stands.

use lus_core::class::Class4;
use lus_core::value::{Env, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Ast, Binder as AstBinder, Expr, ExprId};
use lus_syntax::ast::{FunctionData, FunctionId};
use lus_syntax::ast::{Mark as AstMark, NodeId};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, LevelId, Mark, Name, Origin, TelescopeId, TermId};
use lus_term::library::Known;
use lus_term::signature::{GlobalDecl, GlobalKind};
use lus_term::term::{Binder, LetData, PiClass, Role, SortClass, Term, Unfold, Written};

use crate::ctx::{Ctx, InFront, Position, SelfFunction};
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
pub struct SignatureLocal<'r> {
    /// Its name as the source wrote it.
    pub sym: Option<Symbol>,
    /// Its name, for printing.
    pub name: Name,
    /// Its type, under the binders before it.
    pub ty: Value<'r>,
    /// Its mark.
    pub mark: Mark,
}

/// A function type as elaboration produces it. The binders are in scope when this is
/// given back; the caller drops them with `Ctx::truncate_locals(outer)`.
pub struct FunctionSignature<'r> {
    /// The binders, with their marks and their implicit flags.
    pub telescope: TelescopeId,
    /// The result type, under the binders.
    pub result: TermId,
    /// The value of the result type, under the binders.
    pub result_ty: Value<'r>,
    /// The function type itself.
    pub pi: TermId,
    /// The level of the function type.
    pub level: LevelId,
    /// How many locals were in scope before the binders.
    pub outer: usize,
    /// The binders as locals, so that a caller can bring them back.
    pub locals: Vec<SignatureLocal<'r>>,
    /// Whether the function runs: an erased function and a tracked one hold
    /// no binder in the program (`lang.md` 1.2).
    pub runs: bool,
    /// Whether the function is tracked: it holds a binder declared `linear` as a
    /// token (`lang.md` 1.2).
    pub tracked: bool,
}

/// A function type, or a function with a body.
pub fn infer_function<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
) -> Elab<'r, (TermId, Value<'r>)> {
    infer_function_of_class(ctx, expr, id, self_as, PiClass::Computed)
}

/// The same, with the class written before `function`: `ghost function` is
/// `PiClass::Zero` (`lang.md` 2.5). `expr` is the whole expression, the mark
/// included, which is what a top-level definition's value is.
pub fn infer_function_of_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    self_as: SelfAs,
    written: PiClass,
) -> Elab<'r, (TermId, Value<'r>)> {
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
        return fix::infer_fix(ctx, expr, id, written);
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
            pi_value,
            SelfFunction::Definition(global),
        );
    }
    let ran = ctx.set_body_runs(signature.runs);
    // The body of a function whose result is `constant U` is run by the
    // checker and by nothing else (`lang.md` 2.15).
    let checker_runs = data.result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    });
    let checker_ran = ctx.set_checker_body(checker_runs || ctx.checker_body());
    let around = ctx.enter_body(signature.tracked);
    let first_parameter = ctx.locals_len();
    open_signature_of(ctx, &signature, self_as == SelfAs::Definition);
    let result_ty = signature.result_ty;
    // A function's body runs where it is called: nothing changed around it
    // is unbound in it, and nothing it changes is unbound after it.
    let saved = ctx.stale_now();
    ctx.set_stale(Vec::new());
    // A parameter whose address the body takes is a cell from the start of
    // the body (`lang.md` 2.10).
    let nodes = [lus_syntax::ast::NodeId::Expr(body)];
    let is_main = self_as == SelfAs::Definition
        && signature.runs
        && defines_main(ctx)
        && takes_host_at_start(ctx, &signature.locals)?;
    let (root, blocking) = match is_main {
        true => {
            let builtins = ctx.cx().signature().builtins();
            (builtins.first_root(), builtins.first_blocking())
        }
        false => (None, None),
    };
    // What `main` holds from its first statement: the `Mask` of the
    // first thread, its `Blocking`, then the access to each cell of static
    // memory, then the `Device` of each declared value (`lang.md` 4.2).
    let mut statics = |ctx: &mut Ctx<'_, 'r>| match is_main {
        true => crate::statics::under_accesses(ctx, origin, &mut |ctx| {
            crate::devices::under_devices(ctx, origin, &mut |ctx| check(ctx, body, &result_ty))
        }),
        false => check(ctx, body, &result_ty),
    };
    let mut held = |ctx: &mut Ctx<'_, 'r>| match blocking {
        Some(blocking) => under_first_root(ctx, blocking, "may", origin, &mut statics),
        None => statics(ctx),
    };
    let body =
        crate::memory::with_cells(
            ctx,
            first_parameter,
            &nodes,
            body,
            origin,
            &mut |ctx| match root {
                Some(root) => under_first_root(ctx, root, "root", origin, &mut held),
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
fn defines_main<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.definition()
        .is_some_and(|definition| ctx.text(definition.sym) == "main")
}

/// Whether the binders of a function are the one `Host(.Nil)` that `main`
/// takes (`lang.md` 4.2). A function named `main` of another type holds no
/// token from its first statement.
///
/// # Cost
///
/// One force of the type of the one binder and of its index.
///
/// # Mirrors
///
/// `lus_kernel::held::start_of_main`, which reads the tokens at the start of
/// `main` only where it takes `Host(.Nil)` and nothing else.
///
/// # Called by
///
/// [`infer_function_of_class`].
fn takes_host_at_start<'r>(ctx: &Ctx<'_, 'r>, locals: &[SignatureLocal<'r>]) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(host), Some(nil)) = (
        builtins.global(Known::EffectsHost),
        builtins.ctor(Known::PreludeListNil),
    ) else {
        return Ok(false);
    };
    let [only] = locals else {
        return Ok(false);
    };
    let ty = ctx.force(&only.ty)?;
    let Some((global, [done])) = ty.call() else {
        return Ok(false);
    };
    if global != host {
        return Ok(false);
    }
    Ok(matches!(ctx.force(done)?, Value::Ctor(ctor, ..) if ctor == nil))
}

/// The body of `main`, with a token of the first thread in scope from its
/// first statement, with no name: its `Mask` (`lang.md` 4.8) or its
/// `Blocking` (`lang.md` 4.2). It is a binding around the body, which the
/// search finds by its type; `named` is the name the binding carries.
fn under_first_root<'r>(
    ctx: &mut Ctx<'_, 'r>,
    root: GlobalId,
    named: &str,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let Some(ty) = ctx.cx().signature().global(root).map(|decl| decl.ty) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let ty_value = ctx.eval_in(&Env::empty(), ty)?;
    let value = ctx.add_mention(lus_core::make::Head::Global(root), origin);
    let name = ctx.made_name(named);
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
/// (`lang.md` 1.4). `written` is the class written before `function`, and
/// the roles of the binders follow the class of the function type
/// (`lang.md` 2.3 and 2.5).
pub fn signature_of_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    written: PiClass,
) -> Elab<'r, FunctionSignature<'r>> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    // A result `constant U` stands on the type of a definition at the top
    // level or of a declared function, and on no other function type: the
    // checker never runs a function value (`lang.md` 2.15).
    if let Some(result) = data.result
        && !ctx.is_own_function(id)
        && ctx
            .ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    {
        return Err(plain_prefix_error(
            ctx,
            result,
            CONST_RESULT_ON_A_DEFINITION,
        ));
    }
    let origin = ctx.origin_of_expr(expr);
    let list = ctx.binders(data.params);
    let outer = ctx.locals_len();
    let around = *ctx.env();
    let level = ctx.fresh_level();
    let first_edge = ctx.levels().edge_count();
    let was = ctx.set_position(Position::Erased);
    // The binders are no part of a result that is being read around them.
    let outside = ctx.set_parameters(None);
    // A function type, and a definition at the top level or a declared
    // function, has a type of its own whose calls through a binder are
    // terms (rule 6 of `lang.md` 1.3); a lambda has none.
    let own_type = data.body.is_none() || ctx.is_own_function(id);
    let made = binders_and_result(ctx, expr, &list, (data.result, own_type), level, written);
    ctx.set_parameters(outside);
    ctx.set_position(was);
    let (mut binders, entries, locals, result, result_ty, class, pending, hidden) = made?;
    let level = ctx.greatest_below(level, first_edge, origin)?;
    let callee = match class {
        PiClass::Zero => Callee::Erased,
        // A tracked function is a counted callee, as one that runs is
        // (`lang.md` 2.3).
        PiClass::Tracked => Callee::Runtime,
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
    // The type of a definition is read by the passes over the core, which
    // ask the same of it (`lus_core::check::erased::check_group`).
    if class == PiClass::Zero && !ctx.is_own_function(id) {
        let shown = (&list[..], &hidden[..]);
        zero_mark(ctx, expr, shown, (&binders, &entries), result, &around)?;
    }
    // In a field of a `type` being declared, a result `Self(..)` is stuck
    // and its class not known yet: the field is read again once the type
    // has one, and that reading checks the defaults (`lang.md` 2.3, 2.4).
    let waiting = class == PiClass::Computed
        && ctx.lookup_self_type().is_some()
        && roles::class_here(ctx, &result_ty)? == Class4::Unknown;
    match waiting {
        true => roles::assign_waiting(ctx, callee, &mut binders, &entries)?,
        false => {
            roles::assign(ctx, callee, &mut binders, &entries)?;
            roles::check_found(ctx, &binders, &entries, &[result])?;
        }
    }
    // A hidden binder is always left out: the call finds it.
    for at in hidden {
        if let Some(binder) = binders.get_mut(at) {
            binder.role = Role::Implicit;
            binder.implicit = true;
        }
    }
    // In a function the checker runs, `constant T` at the head of a binder's
    // type makes a binder of that function and no key (`lang.md` 2.15): a
    // call writes it by name, as it writes any binder that runs. What it is
    // given is still closed and computed.
    let checker_runs = data.result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    });
    if checker_runs && callee == Callee::Runtime && pending.is_none() {
        // Each binder of it declared `linear` or `free` is a `constant` (LUS2033).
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

/// What LUS2018 says of a `ghost function` that its result erases already.
const ZERO_SAYS_NOTHING: &str =
    "the `ghost` says nothing: the result erases the function already, so write `function`";

/// What LUS2018 says of a binder of a `ghost function` that is used once.
const ZERO_ON_THE_BINDER: &str = "a `ghost function` counts nothing, so it takes nothing that is used once: write `ghost` on the binder, which then only mentions the value";

/// LUS2018 for what `ghost function` asks wherever it is written (`lang.md`
/// 1.2): the function is not one its result erases already, and a binder
/// with no mark is not of a type known to be used once. `shown` is the
/// binders as written and the places of the hidden ones among `signed`, the
/// binders and their entries; `around` is the scope the type stands in.
///
/// # Cost
///
/// One telescope added to the store, one term, one [`Ctx::eval_in`] of the
/// function type with its class computed and one [`roles::class_here`] of
/// it. Then one look at each binder's entry.
///
/// # Mirrors
///
/// `lus_kernel::typing::zero_function`, what `ghost function` asks of a
/// function type (`lang.md` 1.2).
///
/// # Called by
///
/// [`signature_of_class`].
fn zero_mark<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    shown: (&[AstBinder], &[usize]),
    signed: (&[Binder], &[Entry<'r>]),
    result: TermId,
    around: &Env<'r>,
) -> Elab<'r, ()> {
    let (list, hidden) = shown;
    let (binders, entries) = signed;
    let origin = ctx.origin_of_expr(expr);
    let telescope = ctx.cx_mut().store_mut().add_telescope(binders);
    let computed = ctx.add(Term::Pi(telescope, result, PiClass::Computed), origin);
    let value = ctx.eval_in(around, computed)?;
    if roles::class_here(ctx, &value)? == Class4::Zero {
        return Err(plain_prefix_error(ctx, expr, ZERO_SAYS_NOTHING));
    }
    let written = (0..binders.len()).filter(|at| !hidden.contains(at));
    for (at, source) in written.zip(list) {
        let (Some(binder), Some(entry)) = (binders.get(at), entries.get(at)) else {
            continue;
        };
        if binder.written == Written::None && matches!(entry.class, Class4::One | Class4::Tracked) {
            return Err(plain_prefix_error(ctx, source.ty, ZERO_ON_THE_BINDER));
        }
    }
    Ok(())
}

/// What [`binders_and_result`] gives: the binders, what their roles are read
/// from, the binders as locals, the result and its value, the class of the
/// function type, the first error of a default and the hidden binders.
type Signed<'r> = (
    Vec<Binder>,
    Vec<Entry<'r>>,
    Vec<SignatureLocal<'r>>,
    TermId,
    Value<'r>,
    PiClass,
    Option<ElabError<'r>>,
    Vec<usize>,
);

/// The binders of a signature, each pushed as it is read, and the result.
fn binders_and_result<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    list: &[AstBinder],
    (written_result, own_type): (Option<ExprId>, bool),
    level: LevelId,
    written: PiClass,
) -> Elab<'r, Signed<'r>> {
    let origin = ctx.origin_of_expr(expr);
    let from = ctx.locals_len();
    let mut binders = Vec::with_capacity(list.len());
    let mut entries = Vec::with_capacity(list.len());
    let mut locals = Vec::with_capacity(list.len());
    let mut pending = None;
    let mut hidden = Vec::new();
    // A binder the type calls through is known before the types that call
    // through it are read (rule 6 of `lang.md` 1.3).
    let called = match own_type {
        true => ctx
            .ast()
            .map(|ast| called_in_text(ast, list, written_result))
            .unwrap_or_default(),
        false => Vec::new(),
    };
    for (place, binder) in list.iter().enumerate() {
        // Each `_` in the place of an argument of the parameter's type is a
        // binder with no name in front of the parameter, which the call
        // finds by unification (`lang.md` 2.3).
        let made = elab_binder_naming(ctx, binder, Some(level), &mut |_, nameless, ty| {
            hidden.push(binders.len());
            locals.push(SignatureLocal {
                sym: None,
                name: nameless.name,
                ty,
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
        let known = called.get(place).copied().unwrap_or(false)
            && !made.binder.key
            && matches!(made.entry.class, Class4::One | Class4::Many)
            && !crate::hoist::acts_by_type(ctx, &made.value);
        let level = ctx.push_bound(Some(binder.name.sym), name, made.value, Some(mark));
        // A key is no variable of the program in the binders after it and
        // in the result either (`lang.md` 2.15).
        if made.binder.key {
            ctx.set_key(level);
        }
        if known {
            ctx.set_known(level);
        }
        locals.push(SignatureLocal {
            sym: Some(binder.name.sym),
            name,
            ty: made.value,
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
fn result_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    written_result: Option<ExprId>,
    of_result: LevelId,
) -> Elab<'r, TermId> {
    match written_result {
        // `constant U` at the head of a result says the function runs in the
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
pub fn open_signature<'r>(ctx: &mut Ctx<'_, 'r>, signature: &FunctionSignature<'r>) {
    open_signature_of(ctx, signature, false);
}

/// [`open_signature`], where `own` says that the function is a definition at
/// the top level: a binder its declared type calls through is a function
/// value whose calls are terms in the body too (rule 6 of `lang.md` 1.3). A
/// lambda has no type of its own, so none of its binders is one.
pub fn open_signature_of<'r>(ctx: &mut Ctx<'_, 'r>, signature: &FunctionSignature<'r>, own: bool) {
    let called = match own {
        true => {
            lus_core::check::action::called_through(ctx.cx(), signature.telescope, signature.result)
                .unwrap_or_default()
        }
        false => Vec::new(),
    };
    // A key is closed inside the body (`lang.md` 2.15), so the local keeps
    // what the binder says.
    let binders: Vec<(bool, Origin)> = ctx
        .cx()
        .store()
        .telescope(signature.telescope)
        .map(|binders| binders.to_vec())
        .unwrap_or_default()
        .iter()
        .map(|binder| {
            let at = ctx.cx().store().origin(binder.ty).unwrap_or_default();
            (binder.key, at)
        })
        .collect();
    for (at, local) in signature.locals.iter().enumerate() {
        let known = called.get(at).copied().unwrap_or(false)
            && matches!(local.mark, Mark::Many | Mark::One)
            && !crate::hoist::acts_by_type(ctx, &local.ty);
        let level = ctx.push_bound(local.sym, local.name, local.ty, Some(local.mark));
        let Some((key, written_at)) = binders.get(at).copied() else {
            continue;
        };
        if key {
            ctx.set_key(level);
        } else if known {
            ctx.set_known(level);
        }
        if !written_at.is_checker() {
            ctx.set_written_at(level, written_at);
        }
    }
}

// ---- the prefixes of a binder's type ----------------------------------------

/// What the words at the head of a binder's type say, in the order they
/// stand: a mark, then `constant` (`lang.md` 2.1).
#[derive(Clone, Copy, Debug)]
pub struct Prefix {
    /// The mark and the expression it heads, when one is written. A mark
    /// before `Type`, `type`, `function` or a tuple type with `ghost` is part of
    /// that type and no mark of the binder.
    pub mark: Option<(AstMark, ExprId)>,
    /// `constant`, which makes the binder a key, with the expression it heads.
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
    // `constant T` at the head is a key, and `constant Type` is `Type`, whose
    // binder is a key without the word (`lang.md` 2.15).
    if let Some(inner) = under_const(ast, prefix.ty) {
        if !matches!(ast.expr(inner), Expr::Type) {
            prefix.key = Some(prefix.ty);
        }
        prefix.ty = inner;
    }
    prefix
}

/// The type `T` of a written `constant T`, and `None` for a type written with
/// no `constant` at its head (`lang.md` 2.15).
///
/// It is asked where a type is written, so the `constant` there stands before a
/// type: the type of its computed values, and never a computation.
pub fn under_const(ast: &Ast, written: ExprId) -> Option<ExprId> {
    match *ast.expr(written) {
        Expr::Const(inner) => Some(inner),
        _ => None,
    }
}

/// Whether an expression is `constant Type`, which is `Type` (`lang.md` 2.15).
pub fn is_const_of_type(ast: &Ast, expr: ExprId) -> bool {
    under_const(ast, expr).is_some_and(|inner| matches!(ast.expr(inner), Expr::Type))
}

/// Whether a written type is a function whose result is `constant U`, which
/// runs in the checker at every call (`lang.md` 2.15). A class written before
/// `function` is looked through.
pub fn result_is_const(ast: &Ast, written: ExprId) -> bool {
    let Some(id) = function_written(ast, written) else {
        return false;
    };
    ast.function(id)
        .and_then(|data| data.result)
        .is_some_and(|result| under_const(ast, result).is_some())
}

/// Which binders of a written signature its own type calls through: a binder
/// after it, or the result, holds a call whose callee is its name (rule 6 of
/// `lang.md` 1.3). It is read off the text, so that it is known before the
/// types that hold the calls are elaborated, and it is what
/// [`lus_core::check::action::called_through`] reads of the type those give:
/// the types of the later binders open the binder before them, so the core
/// cannot be read before them. A name bound again, by a later binder of the
/// list or a binder of a function type inside, is no longer the binder.
fn called_in_text(ast: &Ast, list: &[AstBinder], result: Option<ExprId>) -> Vec<bool> {
    let mut called = vec![false; list.len()];
    for (place, binder) in list.iter().enumerate() {
        let sym = binder.name.sym;
        let later = list.get(place.saturating_add(1)..).unwrap_or_default();
        // The type of a binder of the same name still sees this one; what
        // comes after it sees that binder.
        let shadowed = later.iter().position(|other| other.name.sym == sym);
        let mut todo: Vec<NodeId> = later
            .iter()
            .take(shadowed.map_or(later.len(), |at| at.saturating_add(1)))
            .map(|later| NodeId::Expr(later.ty))
            .collect();
        if shadowed.is_none() {
            todo.extend(result.map(NodeId::Expr));
        }
        while let Some(node) = todo.pop() {
            if let NodeId::Expr(at) = node {
                match *ast.expr(at) {
                    Expr::Call { head, .. } if matches!(*ast.expr(head), Expr::Name(name) if name.sym == sym) =>
                    {
                        if let Some(flag) = called.get_mut(place) {
                            *flag = true;
                        }
                        break;
                    }
                    Expr::Function(id)
                        if ast.function(id).is_some_and(|data| {
                            ast.binders(data.params)
                                .iter()
                                .any(|inner| inner.name.sym == sym)
                        }) =>
                    {
                        continue;
                    }
                    _ => {}
                }
            }
            todo.extend(ast.children(node));
        }
    }
    called
}

/// Why a result `constant U` anywhere but on the type of a definition at the
/// top level, of a declared function or of a local function a block binds is
/// LUS2018 (`lang.md` 2.15).
const CONST_RESULT_ON_A_DEFINITION: &str = "a result `constant U` stands only on the type of a \
     definition at the top level, of a declared function or of a local function a block binds \
     by its name, since the checker never runs a function value: bind this function to a name, \
     or write it at the top level";

/// The function a block binds by its name that is a definition at the top
/// level (`lang.md` 2.15): one whose result is `constant U`, which the checker
/// runs, or one with a key, a `Type` binder or a binder of a family of types,
/// which is compiled once for each instance. Where nothing runs, `erased`,
/// such a function is never compiled and chooses nothing, so only the first
/// is.
pub fn local_lifted_function(ast: &Ast, value: ExprId, erased: bool) -> Option<FunctionId> {
    let Expr::Function(id) = *ast.expr(value) else {
        return None;
    };
    let data = ast.function(id)?;
    data.body?;
    let checker = data
        .result
        .and_then(|result| under_const(ast, result))
        .is_some();
    let chooses = ast
        .binders(data.params)
        .iter()
        .any(|binder| chosen_written(ast, binder.ty));
    (checker || chooses && !erased).then_some(id)
}

/// Whether every local of the scope a function's text names is erased there,
/// a key or a type: what a function that runs may capture (`lang.md` 2.5),
/// and so what a local function lifted to a definition takes as binders. A
/// function that names a local of the program is not lifted: it stays a
/// local function, whose choice and capture are refused where they stand.
/// A name its own body binds again is read as the local, which only keeps
/// such a function from being lifted.
pub fn names_only_erased<'r>(ctx: &Ctx<'_, 'r>, value: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return true;
    };
    let own: Vec<Symbol> = match *ast.expr(value) {
        Expr::Function(id) => ast
            .function(id)
            .map(|data| {
                ast.binders(data.params)
                    .iter()
                    .map(|binder| binder.name.sym)
                    .collect()
            })
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    ast.bare_names(vec![NodeId::Expr(value)]).all(|found| {
        own.contains(&found.sym)
            || ctx
                .lookup_local(found.sym)
                .and_then(|at| ctx.local(at))
                .is_none_or(|local| local.key || !(local.in_program || local.tracked))
    })
}

/// Whether a binder's written type makes it chosen at compile time: `constant
/// T`, a key; `Type`, under any mark; or a function type whose result is
/// `Type`, a family of types (`lang.md` 2.15).
fn chosen_written(ast: &Ast, written: ExprId) -> bool {
    let mut at = written;
    while let Expr::Marked { inner, .. } = *ast.expr(at) {
        at = inner;
    }
    match *ast.expr(at) {
        Expr::Const(_) | Expr::Type => true,
        Expr::Function(id) => ast
            .function(id)
            .and_then(|data| data.result)
            .is_some_and(|result| {
                let mut at = result;
                while let Expr::Marked { inner, .. } = *ast.expr(at) {
                    at = inner;
                }
                matches!(ast.expr(at), Expr::Type)
            }),
        _ => false,
    }
}

/// A local function a block binds by its name, made a definition at the top
/// level whose name the block binds (`lang.md` 2.15). It is elaborated where
/// it is written, as any local function, and its holes are decided at its
/// end, so that what it is stands whole when it is lifted.
///
/// One whose result is `constant U` names no local of the scope: the checker
/// runs it apart from the scope, at each call. One with a key or a `Type`
/// binder takes what it names of the scope as binders of its own, before
/// its own ([`lift_function`]), and each call gives them.
///
/// # Cost
///
/// One walk of the names its text writes, one elaboration of the function,
/// one decision of each hole it holds, one [`zonk`] of its term and of its
/// type, and one [`lift_function`].
///
/// # Called by
///
/// `crate::block::one_statement`.
pub fn lift_local_function<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (name, value, id): (lus_syntax::ast::Ident, ExprId, FunctionId),
) -> Elab<'r, ()> {
    let checker = ctx.ast().is_some_and(|ast| {
        ast.function(id)
            .and_then(|data| data.result)
            .and_then(|result| under_const(ast, result))
            .is_some()
    });
    if checker && let Some(ast) = ctx.ast() {
        let own: Vec<Symbol> = ast
            .function(id)
            .map(|data| {
                ast.binders(data.params)
                    .iter()
                    .map(|binder| binder.name.sym)
                    .collect()
            })
            .unwrap_or_default();
        let named = ast
            .bare_names(vec![NodeId::Expr(value)])
            .find(|found| !own.contains(&found.sym) && ctx.lookup_local(found.sym).is_some());
        if let Some(found) = named {
            return Err(names_a_local(ctx, found));
        }
    }
    let first_site = ctx.hole_sites().len();
    let allowed = ctx.allow_own_function(id);
    // Its `constant`s and keys are settled where it ends, those of the
    // definition around it at that definition's end.
    let (outer_consts, outer_keys) = (ctx.take_const_sites(), ctx.take_key_sites());
    let made = infer_function(ctx, value, id, SelfAs::Local).and_then(|made| {
        crate::constant::settle_local(ctx)?;
        Ok(made)
    });
    ctx.put_back_sites(outer_consts, outer_keys);
    if allowed {
        ctx.forget_own_function(id);
    }
    let (term, ty) = made?;
    let holes: Vec<lus_term::ids::MetaId> = ctx
        .hole_sites()
        .since(first_site)
        .filter_map(|(_, site)| site.meta)
        .collect();
    for hole in holes {
        ctx.decide_hole_here(hole)?;
    }
    let depth = ctx.depth();
    let term = zonk(ctx.cx_mut(), depth, term)?;
    let ty = ctx.quote(&ty)?;
    let ty = zonk(ctx.cx_mut(), depth, ty)?;
    for part in [term, ty] {
        if let Some(unknown) = has_unsolved_meta(ctx.cx(), part) {
            return Err(ElabError::Unsolved(unknown));
        }
        if checker {
            let named = lus_core::strict::variables_named(ctx.cx(), part, depth)?;
            if !named.is_empty() {
                let at = ctx.expr_loc(value);
                return Err(ElabError::of(Diagnostic::new(
                    codes::PREFIX_DOES_NOT_FIT,
                    at,
                    "a local function whose result is `constant U` holds a proof or a type \
                         that reads a local of the scope: the checker runs it apart from the \
                         scope, so give what it reads to it as a binder"
                        .to_string(),
                )));
            }
        }
    }
    let text = ctx.name(name.sym);
    let mut lifted = lift_function(ctx, text, term, ty)?;
    lifted.site = Some(value);
    if checker {
        ctx.cx_mut()
            .signature_mut()
            .set_runs_in_checker(lifted.global)?;
    }
    bind_lifted(ctx, name.sym, text, lifted);
    Ok(())
}

/// A local function made a definition at the top level: the global, and the
/// levels of the scope it takes as its first binders.
#[derive(Clone, Debug)]
pub struct Lifted {
    /// The definition.
    pub global: GlobalId,
    /// The levels of the scope it names, in order: a call gives each of them
    /// to the binders the definition takes first.
    pub captures: Vec<lus_term::ids::Lvl>,
    /// Its own binders, after those: the telescope a call reads its
    /// arguments against.
    pub own: TelescopeId,
    /// The expression that writes the function, which a fuel the checker
    /// makes for it names (`lang.md` 2.14).
    pub site: Option<ExprId>,
    /// The type the global was declared with: a walk the checker undoes
    /// takes the global back, and its id may name another one after.
    pub ty: TermId,
}

/// One function of a cycle lifted together, elaborated in the current scope:
/// its name, its term (a `Lam`, or the `Fix` of one that calls itself), its
/// function type, and the local that names it in the scope where the other
/// functions of the cycle call it by that local.
#[derive(Clone, Copy, Debug)]
pub struct ToLift {
    /// What the definition is called.
    pub name: Name,
    /// The function.
    pub term: TermId,
    /// Its type.
    pub ty: TermId,
    /// The local of the scope the other functions call it by, if any.
    pub local: Option<lus_term::ids::Lvl>,
}

/// Makes a function elaborated in the current scope a definition at the top
/// level (`lang.md` 2.15): [`lift_cycle`] of the one function.
///
/// # Cost
///
/// As [`lift_cycle`].
///
/// # Called by
///
/// [`lift_local_function`].
pub fn lift_function<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Name,
    term: TermId,
    ty: TermId,
) -> Elab<'r, Lifted> {
    let one = ToLift {
        name,
        term,
        ty,
        local: None,
    };
    lift_cycle(ctx, &[one])?
        .pop()
        .ok_or(ElabError::Core(CoreError::BadId))
}

/// Makes functions elaborated in the current scope that call each other
/// definitions at the top level, one for each (`lang.md` 2.15). Each term is
/// a `Lam` or the `Fix` of one that calls itself, and each type its function
/// type, all under the scope as it stands, holding no unknown.
///
/// Each definition's binders are the locals of the scope the functions name,
/// outermost first, then its own. A local they name is one a term or a type
/// names, but the locals that name the functions themselves, and the locals
/// their types name in turn. The functions share them, since a call of one
/// gives them to it. A key of the scope stays a key, so each definition is
/// compiled once for each of its values; a `Type` binder or a family stays
/// one; any other is erased, since a function captures only erased values
/// (`lang.md` 2.5). Every definition is declared before any body is made, so
/// a call of a function of the cycle, by its local or by a `Fix`'s self name,
/// is a call of its definition, which gives the shared binders first.
///
/// # Cost
///
/// One walk of each term and each type for the variables they name, one for
/// the type of each local named, one walk of each term for the calls of the
/// cycle, and one [`lus_core::weaken::rename`] of each term and type; for a
/// `Fix`, one more walk of its body. One global is declared for each
/// function.
///
/// # Called by
///
/// [`lift_function`].
pub fn lift_cycle<'r>(ctx: &mut Ctx<'_, 'r>, members: &[ToLift]) -> Elab<'r, Vec<Lifted>> {
    use lus_term::ids::{Ix, Lvl};
    let depth = ctx.depth();
    let named_by: std::collections::BTreeSet<u32> = members
        .iter()
        .filter_map(|member| member.local)
        .map(|level| level.0)
        .collect();
    let as_levels = |named: std::collections::BTreeSet<u32>, at: Lvl| -> Vec<u32> {
        named
            .into_iter()
            .filter_map(|ix| at.0.checked_sub(ix.saturating_add(1)))
            .collect()
    };
    // The locals named, and those their types name, to a fixed point; the
    // locals of the functions themselves become their definitions.
    let mut captured: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut todo: Vec<u32> = Vec::new();
    for member in members {
        for part in [member.term, member.ty] {
            todo.extend(as_levels(
                lus_core::strict::variables_named(ctx.cx(), part, depth)?,
                depth,
            ));
        }
    }
    let mut types: std::collections::BTreeMap<u32, TermId> = std::collections::BTreeMap::new();
    while let Some(level) = todo.pop() {
        if named_by.contains(&level) || !captured.insert(level) {
            continue;
        }
        let Some(local) = ctx.local_at(Lvl(level)) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let local_ty = local.ty;
        let quoted = lus_core::quote::quote(
            ctx.cx_mut(),
            Lvl(level),
            &local_ty,
            lus_core::quote::QuoteMode::Folded,
        )?;
        let quoted = zonk(ctx.cx_mut(), Lvl(level), quoted)?;
        todo.extend(as_levels(
            lus_core::strict::variables_named(ctx.cx(), quoted, Lvl(level))?,
            Lvl(level),
        ));
        types.insert(level, quoted);
    }
    let captures: Vec<u32> = captured.into_iter().collect();
    let count = u32::try_from(captures.len()).map_err(|_| CoreError::TooDeep)?;
    // A variable of the scope, by its index under `at`, becomes the binder
    // of its capture, by its index under the captures before `before`.
    let moved = |at: Lvl, before: u32, captures: &[u32]| {
        let captures = captures.to_vec();
        move |Ix(ix): Ix| -> Result<Ix, CoreError> {
            let level =
                at.0.checked_sub(ix.saturating_add(1))
                    .ok_or(CoreError::BadId)?;
            let place = captures
                .iter()
                .position(|found| *found == level)
                .ok_or(CoreError::BadId)?;
            let place = u32::try_from(place).map_err(|_| CoreError::TooDeep)?;
            before
                .checked_sub(place.saturating_add(1))
                .map(Ix)
                .ok_or(CoreError::BadId)
        }
    };
    let mut binders = Vec::with_capacity(captures.len());
    for (place, level) in captures.iter().enumerate() {
        let place = u32::try_from(place).map_err(|_| CoreError::TooDeep)?;
        let Some(local) = ctx.local_at(Lvl(*level)) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let (local_name, key, local_ty) = (local.name, local.key, local.ty);
        let written_ty = *types.get(level).ok_or(ElabError::Core(CoreError::BadId))?;
        let renamed = lus_core::weaken::rename(
            ctx.cx_mut(),
            written_ty,
            Lvl(*level),
            &mut moved(Lvl(*level), place, &captures),
        )?;
        // A type or a family is chosen at compile time as a key is; any
        // other value a function names is erased.
        let chosen = matches!(ctx.force(&local_ty)?, Value::Sort(..) | Value::Pi(..))
            && type_former_like(ctx, &local_ty)?;
        let written = match key || chosen {
            true => Written::None,
            false => Written::Ghost,
        };
        let mut binder = Binder::new(local_name, renamed, written, true);
        binder.key = key;
        binders.push(binder);
    }
    // Every definition first, so that a body may call any of them.
    let mut declared = Vec::with_capacity(members.len());
    for member in members {
        let renamed_ty = lus_core::weaken::rename(
            ctx.cx_mut(),
            member.ty,
            depth,
            &mut moved(depth, count, &captures),
        )?;
        let origin = ctx
            .cx()
            .store()
            .origin(member.term)
            .unwrap_or(Origin::CHECKER);
        let Some(Term::Pi(own_telescope, result, class)) = ctx.cx().store().term(renamed_ty) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let own: Vec<Binder> = ctx
            .cx()
            .store()
            .telescope(own_telescope)
            .ok_or(ElabError::Core(CoreError::BadId))?
            .to_vec();
        let mut all = binders.clone();
        all.extend(own.iter().copied());
        let store = ctx.cx_mut().store_mut();
        let telescope = store.add_telescope(&all);
        let pi = store.add(Term::Pi(telescope, result, class), origin);
        let global = ctx.declare_global(
            None,
            GlobalDecl::new(member.name, pi, None, Unfold::Transparent, GlobalKind::Def),
        )?;
        declared.push((global, pi, own, origin));
    }
    // A call of a function of the cycle by its local is a call of its
    // definition, with the captures first, still under the scope.
    let calls = CycleCalls {
        depth,
        callees: members
            .iter()
            .zip(&declared)
            .filter_map(|(member, (global, ..))| Some((member.local?.0, *global)))
            .collect(),
        captures: captures.clone(),
    };
    let mut lifted = Vec::with_capacity(members.len());
    for (member, (global, pi, own, origin)) in members.iter().zip(declared) {
        let called = calls.rewrite(ctx, member.term, 0, 0)?;
        let renamed = lus_core::weaken::rename(
            ctx.cx_mut(),
            called,
            depth,
            &mut moved(depth, count, &captures),
        )?;
        let own_count = u32::try_from(own.len()).map_err(|_| CoreError::TooDeep)?;
        let body = match ctx.cx().store().term(renamed) {
            Some(Term::Lam(lam_telescope, body)) => {
                let mut all = binders.clone();
                all.extend(
                    ctx.cx()
                        .store()
                        .telescope(lam_telescope)
                        .ok_or(ElabError::Core(CoreError::BadId))?
                        .iter()
                        .copied(),
                );
                let store = ctx.cx_mut().store_mut();
                let telescope = store.add_telescope(&all);
                store.add(Term::Lam(telescope, body), origin)
            }
            Some(Term::Fix(id)) => {
                let data = ctx
                    .cx()
                    .store()
                    .fix_data(id)
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                let mut all = binders.clone();
                all.extend(
                    ctx.cx()
                        .store()
                        .telescope(data.telescope)
                        .ok_or(ElabError::Core(CoreError::BadId))?
                        .iter()
                        .copied(),
                );
                let calls = SelfCalls {
                    global,
                    own: own_count,
                    captures: count,
                };
                let body = calls.unfix(ctx, data.body, 0, 0)?;
                let store = ctx.cx_mut().store_mut();
                let telescope = store.add_telescope(&all);
                store.add(Term::Lam(telescope, body), origin)
            }
            _ => return Err(ElabError::Core(CoreError::Malformed)),
        };
        ctx.cx_mut().signature_mut().set_global_body(global, body)?;
        let own = ctx.cx_mut().store_mut().add_telescope(&own);
        lifted.push(Lifted {
            global,
            captures: captures.iter().copied().map(Lvl).collect(),
            own,
            site: None,
            ty: pi,
        });
    }
    Ok(lifted)
}

/// The calls of the functions of a cycle by the locals that name them,
/// written as calls of their definitions, in a term that stands under the
/// scope of `depth` variables.
struct CycleCalls {
    depth: lus_term::ids::Lvl,
    /// The level of the local of each function, with its definition.
    callees: Vec<(u32, GlobalId)>,
    /// The levels the definitions take first.
    captures: Vec<u32>,
}

impl CycleCalls {
    /// The definition the variable `ix`, under `inside` binders of the term,
    /// names, if it names one.
    fn callee(&self, ix: u32, inside: u32) -> Option<GlobalId> {
        let outer = ix.checked_sub(inside)?;
        let level = self.depth.0.checked_sub(outer.saturating_add(1))?;
        self.callees
            .iter()
            .find(|(own, _)| *own == level)
            .map(|(_, global)| *global)
    }

    /// `term`, under `inside` binders of its own.
    fn rewrite<'r>(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Elab<'r, TermId> {
        use lus_term::ids::Ix;
        if self.callees.is_empty() {
            return Ok(term);
        }
        if rec >= MAX_WALK.saturating_mul(32) {
            return Err(ElabError::Core(CoreError::TooDeep));
        }
        let node = ctx
            .cx()
            .store()
            .term(term)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
        let made = match node {
            // A function of the cycle mentioned other than as a callee: a
            // function with a choice is no value (`lang.md` 2.15).
            Term::Var(Ix(ix)) if self.callee(ix, inside).is_some() => {
                return Err(ElabError::Core(CoreError::Malformed));
            }
            Term::App(head, args)
                if let Some(Term::Var(Ix(ix))) = ctx.cx().store().term(head)
                    && let Some(global) = self.callee(ix, inside) =>
            {
                let args = ctx.cx().store().terms(args).to_vec();
                let mut given = Vec::with_capacity(args.len().saturating_add(self.captures.len()));
                for level in &self.captures {
                    let ix = inside
                        .saturating_add(self.depth.0)
                        .saturating_sub(level.saturating_add(1));
                    given.push(ctx.add(Term::Var(Ix(ix)), origin));
                }
                for arg in args {
                    given.push(self.rewrite(ctx, arg, inside, rec.saturating_add(1))?);
                }
                let callee = lus_core::make::add_global(ctx.cx_mut(), global, origin);
                let range = ctx.cx_mut().store_mut().add_terms(&given);
                Term::App(callee, range)
            }
            _ => {
                let children =
                    lus_term::children::children(ctx.cx().store(), ctx.cx().signature(), node)?;
                let mut replaced = Vec::with_capacity(children.len());
                for child in children.iter() {
                    replaced.push(self.rewrite(
                        ctx,
                        child.term,
                        inside.saturating_add(child.binders),
                        rec.saturating_add(1),
                    )?);
                }
                let mut at = 0usize;
                let mut put = |_: &mut lus_core::eval::Cx<'r>, child: lus_term::children::Child| {
                    let found = replaced.get(at).copied().unwrap_or(child.term);
                    at += 1;
                    Ok(found)
                };
                match lus_core::rebuild::map_children(ctx.cx_mut(), node, &mut put)? {
                    Some(moved) => moved,
                    None => return Ok(term),
                }
            }
        };
        Ok(ctx.add(made, origin))
    }
}

/// Whether a type is a sort or a function type into one: what a `Type`
/// binder or a family has.
fn type_former_like<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let mut current = ctx.force(ty)?;
    let mut depth = ctx.depth();
    for _ in 0..MAX_WALK {
        match current {
            Value::Sort(..) => return Ok(true),
            Value::Pi(closure, _) => {
                let arity = ctx.cx().store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..arity)
                    .map(|place| Value::var(lus_term::ids::Lvl(depth.0.saturating_add(place))))
                    .collect();
                depth = lus_term::ids::Lvl(depth.0.saturating_add(arity));
                let body = lus_core::eval::close_body(ctx.cx(), &closure, &fresh, 0)?;
                current = ctx.force(&body)?;
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// The body of a lifted `Fix` written again as the body of its definition:
/// its self name, index 0 under its binders, is gone, and a call of it is a
/// call of the definition, which gives its captures back first.
struct SelfCalls {
    global: GlobalId,
    /// How many binders the function takes of its own.
    own: u32,
    /// How many captures stand before them.
    captures: u32,
}

impl SelfCalls {
    /// `term`, under `inside` binders of its own past the self name.
    fn unfix<'r>(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Elab<'r, TermId> {
        use lus_term::ids::Ix;
        if rec >= MAX_WALK.saturating_mul(32) {
            return Err(ElabError::Core(CoreError::TooDeep));
        }
        let node = ctx
            .cx()
            .store()
            .term(term)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
        let made = match node {
            Term::Var(Ix(ix)) if ix < inside => return Ok(term),
            // The function itself, mentioned other than as a callee: a
            // function with a choice is no value (`lang.md` 2.15).
            Term::Var(Ix(ix)) if ix == inside => {
                return Err(ElabError::Core(CoreError::Malformed));
            }
            Term::Var(Ix(ix)) => Term::Var(Ix(ix - 1)),
            Term::App(head, args) if matches!(ctx.cx().store().term(head), Some(Term::Var(Ix(ix))) if ix == inside) =>
            {
                let args = ctx.cx().store().terms(args).to_vec();
                let mut given =
                    Vec::with_capacity(args.len().saturating_add(self.captures as usize));
                // The captures stand outside the binders of the function, and
                // the self name is gone.
                for place in 0..self.captures {
                    let ix = inside
                        .saturating_add(self.own)
                        .saturating_add(self.captures - 1 - place);
                    given.push(ctx.add(Term::Var(Ix(ix)), origin));
                }
                for arg in args {
                    given.push(self.unfix(ctx, arg, inside, rec.saturating_add(1))?);
                }
                let callee = lus_core::make::add_global(ctx.cx_mut(), self.global, origin);
                let range = ctx.cx_mut().store_mut().add_terms(&given);
                Term::App(callee, range)
            }
            _ => {
                let children =
                    lus_term::children::children(ctx.cx().store(), ctx.cx().signature(), node)?;
                let mut replaced = Vec::with_capacity(children.len());
                for child in children.iter() {
                    replaced.push(self.unfix(
                        ctx,
                        child.term,
                        inside.saturating_add(child.binders),
                        rec.saturating_add(1),
                    )?);
                }
                let mut at = 0usize;
                let mut put = |_: &mut lus_core::eval::Cx<'r>, child: lus_term::children::Child| {
                    let found = replaced.get(at).copied().unwrap_or(child.term);
                    at += 1;
                    Ok(found)
                };
                match lus_core::rebuild::map_children(ctx.cx_mut(), node, &mut put)? {
                    Some(moved) => moved,
                    None => return Ok(term),
                }
            }
        };
        Ok(ctx.add(made, origin))
    }
}

/// Binds the name of a lifted local function: a call of it is a call of the
/// definition with the captures first (`lang.md` 2.15).
pub fn bind_lifted<'r>(ctx: &mut Ctx<'_, 'r>, sym: Symbol, text: Name, lifted: Lifted) {
    let global = lifted.global;
    ctx.set_lifted(global, lifted);
    ctx.push_from_module(sym, text, crate::ctx::FromModule::Global(global));
}

/// A call of a lifted local function that captures: the definition, and its
/// type with the captures given, so that the call reads only its own
/// arguments; and the terms of the captures. `None` for any other callee.
pub(crate) fn lifted_callee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    callee: ExprId,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>, Vec<TermId>)>> {
    let Expr::Name(name) = ctx.expr(callee) else {
        return Ok(None);
    };
    if ctx.lookup_local(name.sym).is_none() {
        return Ok(None);
    }
    let crate::names::Resolved::Global(global) = crate::names::resolve(ctx, name)? else {
        return Ok(None);
    };
    let Some(lifted) = ctx
        .lifted(global)
        .filter(|found| !found.captures.is_empty())
        .cloned()
    else {
        return Ok(None);
    };
    let (fun, ty) = crate::generalize::mention(ctx, global, origin)?;
    let Value::Pi(closure, class) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let depth = ctx.depth();
    let mut terms = Vec::with_capacity(lifted.captures.len());
    let mut values = Vec::with_capacity(lifted.captures.len());
    for level in &lifted.captures {
        let ix = depth
            .0
            .checked_sub(level.0.saturating_add(1))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let term = ctx.add(Term::Var(lus_term::ids::Ix(ix)), origin);
        values.push(ctx.eval(term)?);
        terms.push(term);
    }
    let env = closure.env.extend(ctx.cx().region(), values);
    let own = lus_core::value::Closure {
        env,
        telescope: lifted.own,
        body: closure.body,
    };
    Ok(Some((fun, Value::Pi(own, class), terms)))
}

/// A local function whose result is `constant U` names a local of the scope
/// (LUS2018, `lang.md` 2.15).
fn names_a_local<'r>(ctx: &Ctx<'_, 'r>, found: lus_syntax::ast::Ident) -> ElabError<'r> {
    let text = ctx.text(found.sym).to_string();
    let at = ctx.loc_of_span(found.span);
    ElabError::of(
        Diagnostic::new(
            codes::PREFIX_DOES_NOT_FIT,
            at,
            format!(
                "a local function whose result is `constant U` names `{text}`, a local of the \
                 scope: the checker runs it apart from the scope, so give `{text}` to it as a \
                 binder"
            ),
        )
        .with_data("local", Data::str(&text)),
    )
}

/// The function a written type or value is, under a class written before
/// `function`.
pub fn function_written(ast: &Ast, written: ExprId) -> Option<FunctionId> {
    let mut at = written;
    while let Expr::Marked { inner, .. } = *ast.expr(at) {
        at = inner;
    }
    match *ast.expr(at) {
        Expr::Function(id) => Some(id),
        _ => None,
    }
}

/// Whether a mark stands on a form whose class it declares: `c Type`,
/// `c type`, `c function` and `ghost (a: T, ...)` (`lang.md` 4.6). `c constant
/// Type` is `c Type` (`lang.md` 2.15).
pub fn is_class_form(ast: &Ast, mark: AstMark, inner: ExprId) -> bool {
    match ast.expr(inner) {
        Expr::Type | Expr::TypeDef(_) => true,
        Expr::Function(_) => mark != AstMark::Prop,
        Expr::TupleType(_) => mark == AstMark::Zero,
        _ => is_const_of_type(ast, inner),
    }
}

/// One binder elaborated: the core binder, with no role yet, and what its
/// role is read from.
pub struct MadeBinder<'r> {
    /// The binder. Its role is given once the class of the callee is known.
    pub binder: Binder,
    /// Its type, as a value.
    pub value: Value<'r>,
    /// What its role is read from.
    pub entry: Entry<'r>,
    /// The error its default gave, which waits for the role: a default on a
    /// binder the call cannot leave out is that error first (`lang.md` 2.3).
    pub pending: Option<ElabError<'r>>,
}

impl<'r> MadeBinder<'r> {
    /// The mark the context keeps for the binder: what is written on it. The
    /// type of an unknown made under the binder carries it, and a written
    /// `linear` stands only on a type of class `free` (`lang.md` 1.2), so the class
    /// itself is never put there.
    pub fn mark(&self) -> Mark {
        self.binder.written.to_mark()
    }
}

/// Elaborates one binder of a signature, a constructor, a `type` or a tuple
/// type: its prefixes, its type, its default. The binders before it are in
/// scope and it is not pushed. `within` is the level of the whole, which the
/// binder's type is at most.
pub fn elab_binder<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<'r, MadeBinder<'r>> {
    let mut made = elab_binder_waiting(ctx, written, within)?;
    match made.pending.take() {
        Some(error) => Err(error),
        None => Ok(made),
    }
}

/// The same, with the error of the default kept in [`MadeBinder::pending`]
/// for the caller to give once the roles are known.
pub fn elab_binder_waiting<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<'r, MadeBinder<'r>> {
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
    let found = written
        .default
        .is_some_and(|default| matches!(ctx.expr(default), Expr::Hole));
    let (default, default_at, pending) = match written.default {
        // `= _` is no value: the checker finds the binder at each call that
        // leaves it out, as `_` written there would (`lang.md` 2.3).
        Some(default) if matches!(ctx.expr(default), Expr::Hole) => {
            (None, Some(ctx.expr_loc(default)), None)
        }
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
        default_found: found,
        default,
        declared: here,
    };
    Ok(MadeBinder {
        binder,
        value,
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
pub fn elab_binder_naming<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &AstBinder,
    within: Option<LevelId>,
    nameless: &mut dyn FnMut(&mut Ctx<'_, 'r>, Binder, Value<'r>),
) -> Elab<'r, MadeBinder<'r>> {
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
        // The type heard may be a `match` stuck on a local, made again from
        // its terms: `Valid(T, contents(numbers(values)))` reads `values`
        // through the `match` of `numbers`. Those terms outlive the read.
        let (read, ty) = ctx.probe(|ctx| {
            let wanted = ctx.want_types(&[*hole]);
            let read = elab_binder_waiting(ctx, written, within);
            let heard = ctx.heard_types(&[*hole], wanted);
            let ty = match heard.first() {
                Some((_, ty)) => crate::block::settled(ctx, ty, depth, 0),
                None => Ok(None),
            };
            (read, ty)
        });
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
        let level = ctx.push_bound(None, name, ty, Some(Mark::Erased));
        ctx.set_in_front(*hole, Some(InFront::Part(level, ty)));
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
                default_found: false,
                declared: Origin::CHECKER,
            },
            ty,
        );
    }
    let made = match failed {
        Some(error) => Err(error),
        None => elab_binder_waiting(ctx, written, within),
    };
    for hole in bound {
        ctx.set_in_front(hole, None);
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
fn given_binder<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: &AstBinder,
    within: Option<LevelId>,
) -> Elab<'r, MadeBinder<'r>> {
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
    let value = parameter.ty;
    let ty = ctx.quote(&value)?;
    // A bare entry is declared at its name, which stands for its type.
    let at_name = ctx.origin_of_span(written.name.span);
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
    // A bare entry may have a default, `read = _`, as any field may
    // (`lang.md` 2.13).
    let found = written
        .default
        .is_some_and(|default| matches!(ctx.expr(default), Expr::Hole));
    let (default, default_at, pending) = match written.default {
        Some(default) if found => (None, Some(ctx.expr_loc(default)), None),
        Some(default) => {
            let at = Some(ctx.expr_loc(default));
            let locals = ctx.locals_len();
            let position = ctx.position();
            match elab_default(ctx, default, &value) {
                Ok(term) => (Some(term), at, None),
                Err(error) => {
                    ctx.truncate_locals(locals);
                    ctx.set_position(position);
                    (None, at, Some(error))
                }
            }
        }
        None => (None, None, None),
    };
    Ok(MadeBinder {
        binder: Binder {
            name: ctx.name(sym),
            ty,
            written: written_mark,
            implicit: false,
            role: Role::Positional,
            key: false,
            default,
            default_found: found,
            declared: at_name,
        },
        value,
        entry: Entry {
            class: roles::effective(written_mark, class),
            default_at,
            ty: value,
        },
        pending,
    })
}

/// LUS2036: a bare entry of a result that names no parameter of the
/// function (`lang.md` 2.5).
fn no_such_parameter<'r>(loc: lus_diag::span::Loc, text: &str) -> ElabError<'r> {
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
pub fn bare_entry_out_of_place<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> ElabError<'r> {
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
/// mark written at its head (`lang.md` 1.2): `x: ghost Option(Heap) = e;` is a
/// ghost, `linear` before a type of class `free` counts the value once, and `free` fits
/// no type of a value. A mark inside the type is the type's own and is
/// elaborated with it.
///
/// `constant T` at the head is the type of a computed `T` (`lang.md` 2.15): the
/// binding has the type `T`, and its value is one the checker computes
/// ([`binds_a_constant`]).
pub fn binding_type<'r>(ctx: &mut Ctx<'_, 'r>, declared: ExprId) -> Elab<'r, (TermId, Written)> {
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

/// True when a binding declared with this type binds a constant: `constant T`
/// stands at the head, under a mark or none, and `T` is no `Type`, which
/// `constant` leaves as it is (`lang.md` 2.15).
pub fn binds_a_constant(ast: &Ast, declared: ExprId) -> bool {
    let ty = match *ast.expr(declared) {
        Expr::Marked { mark, inner } if !is_class_form(ast, mark, inner) => inner,
        _ => declared,
    };
    under_const(ast, ty).is_some_and(|inner| !matches!(ast.expr(inner), Expr::Type))
}

/// The errors of the prefixes that the type itself has no part in
/// (`lang.md` 1.2 and 2.15): a mark on a tuple type and a mark on a key.
fn before_the_type<'r>(ctx: &mut Ctx<'_, 'r>, prefix: &Prefix) -> Elab<'r, ()> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some((mark, at)) = prefix.mark else {
        return Ok(());
    };
    // `ghost (a: T, ...)` is part of the tuple type and never reaches here.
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
            "a key is erased at the call already: the `ghost` says nothing",
        ));
    }
    Ok(())
}

/// What the mark at the head of a binder's type writes, once the class of
/// the type is known (the table of `lang.md` 1.2): `ghost` fits every type but one
/// of class `ghost` with no field that may be used once, `linear`
/// fits a type of class `free`, `tracked` fits a type of class `linear` and a
/// `ghost type` whose fields may be used once, and `free` fits no type but `Type`
/// and `type`. A type of a class not known takes `linear` and `tracked`.
///
/// # Mirrors
///
/// `lus_kernel::class::check_written` checks this again: the mark before a
/// binder's type against the class of the type (`lang.md` 1.2).
pub fn mark_on<'r>(
    ctx: &mut Ctx<'_, 'r>,
    prefix: &Prefix,
    ty: &Value<'r>,
    class: Class4,
) -> Elab<'r, Written> {
    let Some((mark, at)) = prefix.mark else {
        return Ok(Written::None);
    };
    match mark {
        AstMark::Zero => match class {
            // A `ghost type` whose fields may be used once is held `tracked` by a
            // binder of a tracked value: there the `ghost` says that the binder
            // holds no token (`lang.md` 2.4).
            Class4::Zero if !roles::held_once(ctx, ty)? => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "the `ghost` says nothing: the type holds nothing to erase",
            )),
            _ => Ok(Written::Ghost),
        },
        AstMark::One => match class {
            // A type whose class is not known counts as `linear`, and at an
            // instance of class `free` the mark consumes it once.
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
            Class4::One => Err(prefix_error(
                ctx,
                at,
                ty,
                class,
                "the `linear` says nothing",
            )),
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
                    "a copyable value out of the program is only mentioned: write `ghost {text}`"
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
            // A `ghost type` sets the class a binder has with nothing written,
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
                "the `free` says nothing"
            } else {
                "a type is `free` by itself or cannot be"
            };
            Err(prefix_error(ctx, at, ty, class, why))
        }
        AstMark::Prop => Err(prefix_error(ctx, at, ty, class, crate::expr::PROP_PLACE)),
    }
}

/// LUS2018 on a prefix and the type it stands on, with the class of that
/// type (`lang.md` 4.6).
fn prefix_error<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: ExprId,
    ty: &Value<'r>,
    class: Class4,
    why: &str,
) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.expr_loc(at);
    let class_name = roles::class_text(class);
    let mut diagnostic = Diagnostic::new(
        codes::PREFIX_DOES_NOT_FIT,
        loc,
        format!("this prefix does not fit `{text}`, of class `{class_name}`: {why}"),
    )
    .with_data("type", Data::str(text))
    .with_data("class", Data::str(class_name));
    // A mark that says nothing goes, and `tracked` on a copyable value is
    // `ghost`: either way one mark is the one spelling (`lang.md` 1.2).
    let replacement = match (why.contains("says nothing"), class) {
        (true, _) => Some(""),
        (false, Class4::Many) if why.starts_with("a copyable value out of the program") => {
            Some("ghost ")
        }
        _ => None,
    };
    if let (Some(replacement), Expr::Marked { inner, .. }) = (replacement, ctx.expr(at)) {
        let keyword = lus_diag::span::Span::new(loc.span.start, ctx.expr_loc(inner).span.start);
        diagnostic = diagnostic.with_edit(ctx.loc_of_span(keyword), replacement);
    }
    ElabError::of(diagnostic)
}

/// LUS2018 on a prefix whatever the type: the reason says it all.
pub fn plain_prefix_error<'r>(ctx: &Ctx<'_, 'r>, at: ExprId, why: &str) -> ElabError<'r> {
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
fn elab_default<'r>(ctx: &mut Ctx<'_, 'r>, default: ExprId, ty: &Value<'r>) -> Elab<'r, TermId> {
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
fn takes_its_type<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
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
pub fn unit_type<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, TermId> {
    let (unit, _) = crate::block::unit_of(ctx, ctx.expr_loc(expr))?;
    let origin = ctx.origin_of_expr(expr);
    Ok(ctx.add_mention(lus_core::make::Head::Former(unit), origin))
}

/// Whether a function calls itself: it has a label, or its body writes
/// `self` outside any function or `loop` of its own (`lang.md` 2.1).
pub fn calls_itself<'r>(ctx: &Ctx<'_, 'r>, data: &FunctionData, body: ExprId) -> bool {
    data.label.is_some() || ctx.ast().is_some_and(|ast| mentions_self(ast, body))
}

/// Whether `self` stands in an expression and means the function around it:
/// a nested function with a body, and the body of a `loop`, bind a `self` of
/// their own. The first values of a loop's state stand outside the loop.
fn mentions_self(ast: &Ast, expr: ExprId) -> bool {
    let mut todo = vec![NodeId::Expr(expr)];
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(at) = node {
            match *ast.expr(at) {
                Expr::SelfFn => return true,
                Expr::Function(id) if ast.function(id).is_some_and(|data| data.body.is_some()) => {
                    continue;
                }
                Expr::Loop(id) => {
                    let Some(data) = ast.loop_data(id) else {
                        continue;
                    };
                    let starts = ast.loop_states(data.states).iter();
                    todo.extend(starts.filter_map(|state| state.start).map(NodeId::Expr));
                    continue;
                }
                _ => {}
            }
        }
        ast.children_into(node, &mut todo);
    }
    false
}

/// The global the self name of a top-level definition stands for. A definition
/// with a declared type has one already; one with none takes the function's
/// own type.
fn self_global<'r>(ctx: &mut Ctx<'_, 'r>, pi: TermId) -> Elab<'r, GlobalId> {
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
        GlobalDecl::new(
            definition.name,
            pi,
            None,
            Unfold::Transparent,
            GlobalKind::Def,
        ),
    )?;
    ctx.set_definition_global(global);
    Ok(global)
}
