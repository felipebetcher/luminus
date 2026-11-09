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
use lus_term::ids::{GlobalId, LevelId, Lvl, Mark, Name, Origin, TelescopeId, TermId};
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
    // Each binder of it in the program is a `constant`, written or not: what
    // it is given is closed and computed (`lang.md` 2.15).
    if checker_runs && callee == Callee::Runtime && pending.is_none() {
        for (binder, entry) in binders.iter_mut().zip(&entries) {
            if matches!(entry.class, Class4::One | Class4::Many | Class4::Unknown) {
                binder.key = true;
            }
        }
    }
    if checker_runs && callee == Callee::Runtime {
        for (binder, entry) in binders.iter_mut().zip(&entries) {
            if binder.key && binder.role == Role::Implicit && entry.class != Class4::Zero {
                binder.role = Role::Named;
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
/// Both are spellings, so warnings: the kernel holds every binder of a
/// `ghost function` at `ghost`, and checks neither.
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
        // The fix takes the word `ghost` off.
        let loc = ctx.expr_loc(expr);
        let source = ctx.session().sources.text(loc.file);
        let mut diagnostic = plain_prefix(loc, ZERO_SAYS_NOTHING);
        if source
            .get(loc.span.start as usize..)
            .is_some_and(|text| text.starts_with("ghost function"))
        {
            let word = lus_diag::span::Span::new(loc.span.start, loc.span.start.saturating_add(6));
            diagnostic = diagnostic.with_edit(ctx.loc_of_span(word), "");
        }
        ctx.spell(diagnostic);
    }
    let written = (0..binders.len()).filter(|at| !hidden.contains(at));
    for (at, source) in written.zip(list) {
        let (Some(binder), Some(entry)) = (binders.get(at), entries.get(at)) else {
            continue;
        };
        if binder.written == Written::None && matches!(entry.class, Class4::One | Class4::Tracked) {
            // The binder is held at `ghost` anyway; the fix writes it.
            let loc = ctx.expr_loc(source.ty);
            let here = lus_diag::span::Span::empty(loc.span.start);
            let diagnostic =
                plain_prefix(loc, ZERO_ON_THE_BINDER).with_edit(ctx.loc_of_span(here), "ghost ");
            ctx.spell(diagnostic);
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
    // A key of a function that is compiled once per choice is closed at
    // compile time, so its type names keys only (`lang.md` 2.15).
    let checker_runs = written_result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| under_const(ast, result).is_some())
    });
    if written == PiClass::Computed && !checker_runs && pending.is_none() {
        key_types_name_keys(ctx, from, &binders, (&entries, &locals))?;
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

/// LUS2018 at the first key whose type names a binder of the signature that
/// runs and is not chosen at compile time (`lang.md` 2.15): a key is closed
/// where the function is compiled, and so is its type. An erased binder
/// has no value that runs, so a key's type may name it. The binders stand
/// from the local `from`, one local each.
///
/// # Cost
///
/// For each binder one [`lus_core::check::is_chosen`] of its type, and
/// for each key one [`lus_core::strict::variables_named`] of its type.
fn key_types_name_keys<'r>(
    ctx: &mut Ctx<'_, 'r>,
    from: usize,
    binders: &[Binder],
    (entries, locals): (&[Entry<'r>], &[SignatureLocal<'r>]),
) -> Elab<'r, ()> {
    let from = u32::try_from(from).unwrap_or(u32::MAX);
    let mut chosen = Vec::with_capacity(binders.len());
    for (at, ((binder, entry), local)) in binders.iter().zip(entries).zip(locals).enumerate() {
        let depth = Lvl(from.saturating_add(u32::try_from(at).unwrap_or(u32::MAX)));
        let erased = entry.class == Class4::Zero;
        chosen.push(erased || lus_core::check::is_chosen(ctx.cx(), binder, &local.ty, depth)?);
        if !binder.key {
            continue;
        }
        let named = lus_core::strict::variables_named(ctx.cx(), binder.ty, depth)?;
        let not_chosen = named.iter().find_map(|ix| {
            let level = Lvl::of_index(depth, lus_term::ids::Ix(*ix))?;
            let place = usize::try_from(level.0.checked_sub(from)?).ok()?;
            (!chosen.get(place).copied().unwrap_or(true)).then_some(place)
        });
        let Some(place) = not_chosen else {
            continue;
        };
        let origin = ctx.cx().store().origin(binder.ty).unwrap_or_default();
        let key = ctx.text_of(binder.name);
        let other = binders
            .get(place)
            .map(|other| ctx.text_of(other.name))
            .unwrap_or_default();
        let why = format!(
            "the type of the key `{key}` names `{other}`, which runs: a key is closed at compile time, so its type names no binder that runs"
        );
        return Err(ElabError::of(
            Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, ctx.loc(origin), why.clone())
                .with_data("reason", Data::str(why)),
        ));
    }
    Ok(())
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
/// lambda reads them off the type it is checked against
/// (`crate::lambda::check_lambda`).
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

/// The function a block binds by its name, `name = function (...) -> constant
/// U { ... };`, whose result is `constant U`: such a local function is the
/// checker's (`lang.md` 2.15).
pub fn local_checker_function(ast: &Ast, value: ExprId) -> Option<FunctionId> {
    let Expr::Function(id) = *ast.expr(value) else {
        return None;
    };
    let data = ast.function(id)?;
    data.body?;
    data.result
        .and_then(|result| under_const(ast, result))
        .map(|_| id)
}

/// A local function whose result is `constant U`, made a definition at the
/// top level whose name the block binds (`lang.md` 2.15). It names no local of
/// the scope, as a definition at the top level names none: the checker runs
/// it apart from the scope. It is elaborated where it is written, as any
/// local function, and its holes are decided at its end, so that what it is
/// stands whole when a call of it runs. The name then stands for the
/// definition, as a name a block binds from a module does: no term holds it.
///
/// # Cost
///
/// One walk of the names its text writes, one elaboration of the function,
/// one decision of each hole it holds, one [`zonk`] of its term and of its
/// type, and one walk of each for the variables it names.
///
/// # Called by
///
/// `crate::block::one_statement`.
pub fn lift_checker_function<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (name, value, id): (lus_syntax::ast::Ident, ExprId, FunctionId),
) -> Elab<'r, ()> {
    if let Some(ast) = ctx.ast() {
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
    let made = infer_function(ctx, value, id, SelfAs::Local);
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
    let text = ctx.name(name.sym);
    let global = ctx.declare_global(
        None,
        GlobalDecl::new(text, ty, Some(term), Unfold::Transparent, GlobalKind::Def),
    )?;
    ctx.cx_mut().signature_mut().set_runs_in_checker(global)?;
    ctx.push_from_module(name.sym, text, crate::ctx::FromModule::Global(global));
    Ok(())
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
        role: Role::Positional,
        key: prefix.key.is_some(),
        default: written_default(found, default),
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
                role: Role::Implicit,
                key: false,
                default: lus_term::term::Default::None,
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
            role: Role::Positional,
            key: false,
            default: written_default(found, default),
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
            Class4::Zero if !roles::held_once(ctx, ty)? => Ok(prefix_spelling(
                ctx,
                (at, ty, class),
                "the `ghost` says nothing: the type holds nothing to erase",
                (Some(""), Written::None),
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
            Class4::One => Ok(prefix_spelling(
                ctx,
                (at, ty, class),
                "the `linear` says nothing",
                (Some(""), Written::None),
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
                Ok(prefix_spelling(
                    ctx,
                    (at, ty, class),
                    &why,
                    (Some("ghost "), Written::Ghost),
                ))
            }
            // A type that counts as `tracked` is of a class not known: the
            // mark is read at each instance.
            Class4::Tracked if !roles::known_once(ctx, ty)? => Ok(Written::Tracked),
            Class4::Tracked => Ok(prefix_spelling(
                ctx,
                (at, ty, class),
                "the `tracked` says nothing",
                (Some(""), Written::None),
            )),
            // A `ghost type` sets the class a binder has with nothing written,
            // and held `tracked` its fields are held as their own classes
            // say (`lang.md` 2.4).
            Class4::Zero if roles::held_once(ctx, ty)? => Ok(Written::Tracked),
            Class4::Zero => Ok(prefix_spelling(
                ctx,
                (at, ty, class),
                "the `tracked` says nothing: no field of an erased value is used once",
                (Some(""), Written::None),
            )),
        },
        AstMark::Many if class == Class4::Many => Ok(prefix_spelling(
            ctx,
            (at, ty, class),
            "the `free` says nothing",
            (Some(""), Written::None),
        )),
        AstMark::Many => Err(prefix_error(
            ctx,
            at,
            ty,
            class,
            "a type is `free` by itself or cannot be",
        )),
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
    ElabError::of(prefix_diagnostic(ctx, (at, ty, class), why, None))
}

/// LUS2018 as a warning on a mark that is a second spelling: one that says
/// nothing, whose fix deletes it, or `tracked` on a copyable value, whose
/// fix writes `ghost` (`lang.md` 1.2, 8). The binder is read as the first
/// spelling, `means`.
fn prefix_spelling<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (at, ty, class): (ExprId, &Value<'r>, Class4),
    why: &str,
    (replacement, means): (Option<&str>, Written),
) -> Written {
    let diagnostic = prefix_diagnostic(ctx, (at, ty, class), why, replacement);
    ctx.spell(diagnostic);
    means
}

/// The diagnostic of LUS2018 on a prefix, with the edit that writes
/// `replacement` in place of the mark when there is one.
fn prefix_diagnostic<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (at, ty, class): (ExprId, &Value<'r>, Class4),
    why: &str,
    replacement: Option<&str>,
) -> Diagnostic {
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
    if let (Some(replacement), Expr::Marked { inner, .. }) = (replacement, ctx.expr(at)) {
        let keyword = lus_diag::span::Span::new(loc.span.start, ctx.expr_loc(inner).span.start);
        diagnostic = diagnostic.with_edit(ctx.loc_of_span(keyword), replacement);
    }
    diagnostic
}

/// What a declaration writes for a binder left out: `= _` where `found`,
/// else the default elaborated, if any (`lang.md` 2.3).
fn written_default(found: bool, default: Option<TermId>) -> lus_term::term::Default<TermId> {
    match (found, default) {
        (true, _) => lus_term::term::Default::Found,
        (false, Some(default)) => lus_term::term::Default::Given(default),
        (false, None) => lus_term::term::Default::None,
    }
}

/// LUS2018 on a prefix whatever the type: the reason says it all.
pub fn plain_prefix_error<'r>(ctx: &Ctx<'_, 'r>, at: ExprId, why: &str) -> ElabError<'r> {
    ElabError::of(plain_prefix(ctx.expr_loc(at), why))
}

/// The diagnostic of [`plain_prefix_error`], at `loc`.
fn plain_prefix(loc: lus_diag::span::Loc, why: &str) -> Diagnostic {
    Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, loc, why.to_string())
        .with_data("reason", Data::str(why))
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
