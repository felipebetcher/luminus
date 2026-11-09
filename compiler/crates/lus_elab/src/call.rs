//! Calls and implicit arguments.
//!
//! [`match_entries`] performs binder allocation and argument checking. A
//! call, a tuple value, a constructor and a call of a loop use the same
//! telescope matching.

use std::cell::Cell;

use lus_core::check::order::Order;
use lus_core::check::typing::{Locals, type_of};
use lus_core::eval::{Unfolding, force_at_with};
use lus_core::meta::MetaMode;
use lus_core::value::{Closure, Env, Head, Value};
use lus_core::zonk::zonk;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Arg, Expr, ExprId, Range};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, Mark, Origin, TelescopeId, TermId};
use lus_term::library::Known;
use lus_term::term::{Binder, PiClass, Role, Term};

use crate::ctx::{ClassCheck, Ctx, ErasedAs, LeftOut, LocalKind, Position};
use crate::equal_types::{self, Settle, Settled};
use crate::error::{Elab, ElabError};
use crate::expr::{Owed, check, check_result, infer, owed_cast};
use crate::inductive;
use crate::loops;
use crate::names::constructor_of;
use crate::roles::Callee;

/// What runs between binder allocation and argument checking: it is where the expected
/// type of a call meets the result type, before the arguments are checked.
pub type Between<'a, 'r> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>, &[Value<'r>]) -> Elab<'r, ()>;

/// A list of binders and the environment their types are read in: what a
/// call, a lambda, a tuple value or a constructor matches its arguments to.
///
/// # Invariants
///
/// `telescope` names binders whose types stand on `env` and on the binders
/// before them. `results` is empty for a tuple, and for a function holds the one
/// result term, under every binder.
#[derive(Clone)]
pub struct Binders<'r> {
    /// What the types of the binders stand on.
    pub env: Env<'r>,
    /// The binders.
    pub telescope: TelescopeId,
    /// What the binders give, under every binder: the result type of a
    /// function, the indices of the type of a constructor, and nothing for
    /// a tuple.
    pub results: Vec<TermId>,
}

impl<'r> Binders<'r> {
    /// The environment under the first binders, given these values. An
    /// unknown that was solved to a variable is that variable.
    ///
    /// # Cost
    ///
    /// Reads each value that is an unknown through its solution once, with no
    /// glued call unfolded, then extends `env` by all of them: linear in the
    /// number of values, and a new cell each call. A caller that asks for the
    /// environment under each binder in turn ([`match_with`]) pays the square
    /// of the number of binders.
    ///
    /// # Called by
    ///
    /// `crate::call::match_with`, `crate::call::binder_type`,
    /// `crate::call::apply_binders`, `crate::cases::scrutinee_types`,
    /// `crate::tuple::check_tuple`.
    pub fn under(&self, ctx: &Ctx<'_, 'r>, values: &[Value<'r>]) -> Elab<'r, Env<'r>> {
        let mut forced = Vec::with_capacity(values.len());
        for value in values {
            // Only a variable is kept, so a solution is read as far as its
            // head and no call in it runs.
            let seen = match value {
                Value::Flex(..) => force_at_with(ctx.cx(), *value, 0, Unfolding::No)?,
                other => *other,
            };
            forced.push(match seen {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    Value::Rigid(Head::Var(level), spine)
                }
                _ => *value,
            });
        }
        Ok(self.env.extend(ctx.cx().region(), forced))
    }

    /// The binders of a function type or of a tuple type.
    ///
    /// # Cost
    ///
    /// Constant time: it shares the environment.
    ///
    /// # Called by
    ///
    /// [`Binders::of_function`], `crate::cases::match_types`,
    /// `crate::tokens::found_result`, `crate::tuple::check_tuple`.
    pub fn of(closure: &Closure<'r>) -> Binders<'r> {
        Binders {
            env: closure.env,
            telescope: closure.telescope,
            results: Vec::new(),
        }
    }

    /// The binders of a function type, with its result type.
    ///
    /// # Cost
    ///
    /// Constant time: it shares the environment.
    ///
    /// # Called by
    ///
    /// `crate::cases::scrutinee_types`, `crate::cases::match_types`,
    /// [`call`], [`apply_named`].
    pub fn of_function(closure: &Closure<'r>) -> Binders<'r> {
        Binders {
            results: vec![closure.body],
            ..Binders::of(closure)
        }
    }
}

/// What matching the arguments to a telescope gave: one term and one value for
/// each binder, in declaration order.
///
/// # Invariants
///
/// `terms`, `values` and `given` have one entry for each binder of the telescope,
/// in declaration order; `given` is `None` where the call left the binder out.
pub struct Matched<'r> {
    /// The argument terms, the implicit ones too.
    pub terms: Vec<TermId>,
    /// The argument values, in the same order.
    pub values: Vec<Value<'r>>,
    /// The expression each binder was given, when the call wrote one.
    pub given: Vec<Option<ExprId>>,
}

/// `callee(arguments)` in `infer`.
///
/// # Cost
///
/// One [`infer`] of the callee and one [`match_entries`], which checks each
/// argument once; the result type is read by closing the callee's `Pi` at the
/// values. Then [`in_code`] asks `lus_core::eval::gives_a_new_value` of the
/// call term, which evaluates it. When that says the call is no term, the call
/// returns the error that makes the statement around it elaborate again (see
/// [`crate::block::check_block`]).
///
/// # Called by
///
/// [`crate::expr::infer`].
pub fn infer_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
) -> Elab<'r, (TermId, Value<'r>)> {
    call(ctx, expr, callee, args, None)
}

/// `callee(arguments)` in `check`: the expected type meets the result type before
/// the arguments are checked, so that what it fixes is known.
///
/// # Cost
///
/// As [`infer_call`], and in addition the result type under the arguments is
/// checked against `expected` before the arguments are, by one `check_result`.
///
/// # Called by
///
/// `crate::expr::check_form`.
pub fn check_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let (term, _) = call(ctx, expr, callee, args, Some(expected))?;
    Ok(term)
}

fn call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    // `minimum` and `maximum` of an integer type are the extern of the
    // machine, bound in front as an operator is (`lang.md` 2.12).
    if let Some(made) = crate::extremes::call(ctx, expr, expected)? {
        return Ok(made);
    }
    // 1. `.Name(arguments)`: a constructor of the type the place asks for, and
    // nothing else (`lang.md` 2.3).
    if let Expr::Ctor(name) = ctx.expr(callee) {
        let Some(expected) = expected else {
            return Err(crate::names::nothing_gives_its_type(ctx, name));
        };
        // A some-type is the one tuple type a constructor goes through.
        if let Some(term) = crate::some::constructor(ctx, expr, name, args, expected, true)? {
            return Ok((term, *expected));
        }
        let Some(ctor) = constructor_of(ctx, expected, name.sym)? else {
            return Err(crate::names::no_constructor(ctx, name, expected));
        };
        bare_constructor(ctx, ctor, name, args)?;
        let term = inductive::check_constructor(ctx, expr, ctor, args, expected)?;
        return Ok((term, *expected));
    }
    // 1a. `Type.name(arguments)`: that constructor of that type (`lang.md` 2.3).
    if let Some(made) = crate::names::type_constructor(ctx, expr, callee, args, expected)? {
        return Ok(made);
    }
    // 1b. The name of the enclosing `loop` is only legal as a callee, and its
    // call owes the decrease of the measure (`lang.md` 2.8).
    if calls_a_loop(ctx, callee) {
        return loops::call_of_self(ctx, expr, callee, args, expected);
    }
    let origin = ctx.origin_of_expr(expr);
    // A local function made a definition that takes locals of its scope
    // first: those are given here, and the call reads its own binders
    // (`lang.md` 2.15).
    let lifted = crate::function::lifted_callee(ctx, callee, origin)?;
    let (fun, fun_ty, captures) = match lifted {
        Some((fun, ty, captures)) => (fun, ty, captures),
        None => {
            let (fun, ty) = infer(ctx, callee)?;
            (fun, ty, Vec::new())
        }
    };
    // The name of an async function is its machine, and a call of it builds
    // its future: a call of `name#future`. A call that names only keys is
    // the machine at those keys (`lang.md` 2.5).
    let future = match ctx.cx().store().term(fun) {
        Some(Term::Global(global, ..)) => crate::machine::future_of(ctx, global)
            .filter(|_| !crate::machine::names_only_keys(ctx, global, &ctx.args(args))),
        _ => None,
    };
    let (fun, fun_ty) = match future {
        Some(global) => crate::generalize::mention(ctx, global, origin)?,
        None => (fun, fun_ty),
    };
    // A proof of `Equal` at a function type is a function: it is applied at
    // every point (`lang.md` 1.5).
    let fun_ty = match ctx.unfold_equality(&fun_ty)? {
        Some(computed) => computed,
        None => fun_ty,
    };
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(not_a_function(ctx, callee, &fun_ty));
    };
    // A function whose result is `constant U` runs in the checker: its call is
    // computed where it stands (`lang.md` 2.15). `memory.static` is the one
    // that is not run: it stands as the value of a definition at the top
    // level, where it makes a cell, and anywhere else it is an extern with
    // no equation (`lang.md` 2.2 and 2.15).
    if let Some(Term::Global(global, ..)) = ctx.cx().store().term(fun)
        && ctx.cx().signature().runs_in_checker(global)
    {
        let makes_a_cell =
            ctx.cx().signature().builtins().global(Known::MemoryStatic) == Some(global);
        // In an erased position the call is a term that computes where
        // it is read, as a type reads any call (`lang.md` 1.3): it may name
        // a key of the function it stands in, whose value is known only at
        // each instance. The argument of a key is computed as a key is.
        let erased = ctx.position() == Position::Erased && ctx.erased_as() != ErasedAs::Key;
        if !makes_a_cell && !erased && crate::checker_call::stands_alone(ctx) {
            let name = callee_name(ctx, callee).unwrap_or_default();
            let expected = expected.cloned();
            return crate::checker_call::stand(ctx, expr, &name, &mut |ctx| {
                call(ctx, expr, callee, args, expected.as_ref())
            });
        }
        if makes_a_cell && !ctx.take_static_site(expr) {
            return Err(static_is_stuck(ctx, expr, callee));
        }
    }
    let written = ctx.args(args);
    // What the place asks before the call fixes anything, for the spelling
    // of an operator (`lang.md` 2.12).
    let asked = crate::numbers::Asked::of(ctx, expected)?;
    let mut binders = Binders::of_function(&closure);
    let forced = ctx.force(&fun_ty)?;
    let mut callee_kind = Callee::of_function(ctx, &forced)?;
    // A definition that may not end runs, whatever its result, and is never
    // erased (`lang.md` 2.8): one whose result is `Empty` names its runtime
    // binders as any runtime callee does.
    if callee_kind == Callee::Erased
        && written.iter().any(|arg| arg.name.is_some())
        && let Some(Term::Global(global, ..)) = ctx.cx().store().term(fun)
        && lus_core::check::closed::Table::new()
            .may_not_end(ctx.cx(), global)
            .unwrap_or(false)
    {
        callee_kind = Callee::Runtime;
        binders.telescope = crate::roles::runtime_roles(ctx, &closure.env, closure.telescope)?;
    }
    // A type former written with fewer positional arguments than it has
    // positional binders, where each one left is an erased value parameter,
    // is the type of some value of it (`lang.md` 2.3).
    if callee_kind == Callee::Erased
        && crate::some::leaves_out(ctx, fun, binders.telescope, &written)?
    {
        let name = callee_name(ctx, callee);
        return crate::some::former(ctx, origin, (fun, &closure), &written, name, expected);
    }
    let global = match ctx.cx().store().term(fun) {
        Some(Term::Global(global, ..)) => Some(global),
        _ => None,
    };
    let call = Call {
        callee: Some(callee_kind),
        name: callee_name(ctx, callee),
        global,
        inside: from_inside(ctx, callee, fun),
        one_entry: OneEntry::No,
        constructor: false,
        tuple: false,
        made: ctx.is_made(expr),
    };
    // Whether the result type differs from the one the place asks for at an
    // argument of one and the same former, which is a cast of `lang.md` 3.4
    // around the whole call.
    let differs = Cell::new(Owed::Nothing);
    let matched = match expected {
        // 3. The result type under the arguments, against the expected type.
        Some(expected) => {
            let expected = *expected;
            let mut between = |ctx: &mut Ctx<'_, 'r>, values: &[Value<'r>]| {
                let result = ctx.close(&closure, values)?;
                // 3.4 puts no condition on the form of the value, and the
                // whole call is what a cast wraps, so a result type that does
                // not fit is looked at again once the term is built.
                differs.set(check_result(ctx, origin, &result, &expected)?);
                Ok(())
            };
            match_entries(
                ctx,
                &binders,
                &written,
                origin,
                "this call",
                &call,
                Some(&mut between),
            )?
        }
        None => match_entries(ctx, &binders, &written, origin, "this call", &call, None)?,
    };
    orders_admitted(ctx, expr, fun, &binders, &matched)?;
    // A function or a claim an operator writes, written by its name
    // (`lang.md` 2.12).
    crate::numbers::spelled_call(ctx, expr, fun, &written, &matched, asked)?;
    let given: Vec<TermId> = captures.iter().chain(&matched.terms).copied().collect();
    let range = ctx.cx_mut().store_mut().add_terms(&given);
    let mut term = match array_parts(ctx, fun, &matched) {
        Some((elem, len)) => ctx.add(Term::Array(elem, len), origin),
        None => ctx.add(Term::App(fun, range), origin),
    };
    in_code(ctx, expr, term)?;
    let result = match expected {
        Some(expected) => {
            if differs.get() != Owed::Nothing {
                let found = ctx.close(&closure, &matched.values)?;
                term = owed_cast(ctx, differs.get(), term, &found, expected, origin)?;
            }
            *expected
        }
        None => ctx.close(&closure, &matched.values)?,
    };
    Ok((term, result))
}

/// LUS4026 for a call of an atomic instruction given an order it does not
/// admit (`lang.md` 4.10). The order is a key, closed at the call. One that
/// is still a key of the function the call stands in is judged where that
/// function is called with a closed key, by the pass over the core, which
/// follows the key through the definitions that pass it on. A call that
/// stands erased runs nothing and is not judged.
fn orders_admitted<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    fun: TermId,
    binders: &Binders<'r>,
    matched: &Matched<'r>,
) -> Elab<'r, ()> {
    if ctx.stands_erased() {
        return Ok(());
    }
    let Some(Term::Global(global, ..)) = ctx.cx().store().term(fun) else {
        return Ok(());
    };
    let instructions = ctx.cx().signature().builtins().globals(Known::INSTRUCTIONS);
    let Some(instruction) = instructions.iter().position(|one| *one == Some(global)) else {
        return Ok(());
    };
    let list = ctx
        .cx()
        .store()
        .telescope(binders.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // The table is the one the pass over the core reads, by the place of
    // the key among the keys of the instruction.
    let keys = list
        .iter()
        .zip(&matched.values)
        .filter(|(binder, _)| binder.key);
    for (place, (binder, value)) in keys.enumerate() {
        let Some(orders) = lus_core::check::order::admitted(instruction, place) else {
            continue;
        };
        let Value::Ctor(ctor, ..) = ctx.force(value)? else {
            continue;
        };
        let Some(order) = Order::of(ctx.cx().signature().builtins(), ctor) else {
            continue;
        };
        if orders.contains(&order) {
            continue;
        }
        let name = ctx.text_of(binder.name);
        let instruction = ctx.text_of(
            ctx.cx()
                .signature()
                .global(global)
                .ok_or(CoreError::BadId)?
                .name,
        );
        let listed: Vec<String> = orders
            .iter()
            .map(|one| format!("`{}`", one.written()))
            .collect();
        let shown = match listed.split_last() {
            Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
            None => String::new(),
        };
        let loc = ctx.expr_loc(expr);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::ORDER_NOT_ADMITTED,
                loc,
                format!(
                    "`{instruction}` takes `{name}` at {shown}, and this call gives `{}`",
                    order.written()
                ),
            )
            .with_data("instruction", Data::str(instruction))
            .with_data("order", Data::str(order.written()))
            .with_data(
                "admitted",
                Data::List(listed.into_iter().map(Data::Str).collect()),
            ),
        ));
    }
    Ok(())
}

/// A call that is no term stands in code, where a binding holds the new
/// value it gives (`lang.md` 2.7 and rule 6 of 1.3). A call of an action by
/// its name is bound in front of its statement before it is read, and the
/// value a statement binds itself is bound by the statement. Any other call
/// that turns out to be no term, one through a function value that is not
/// known or one that is given a code address that is not closed, is found
/// here: the statement it stands in is elaborated again with the call bound
/// in front of it. Every expression that runs stands under a statement, or
/// under the value of a definition, which says LUS4021 itself, so a call no
/// statement binds is the compiler's own fault. In an erased position such
/// a call is LUS4021.
fn in_code<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, term: TermId) -> Elab<'r, ()> {
    let erased = ctx.position() == Position::Erased;
    if !erased && ctx.stands_in_code(expr) {
        return Ok(());
    }
    if !lus_core::eval::gives_a_new_value(ctx.cx(), ctx.env(), term, 0)? {
        return Ok(());
    }
    if erased {
        return Err(action_not_in_code(ctx, expr));
    }
    let otherwise = crate::error::core_error(&CoreError::Malformed, ctx.expr_loc(expr));
    Err(ElabError::Bind(Box::new(crate::error::Unbound {
        call: expr,
        otherwise,
        failed: None,
        owned: false,
        operator: false,
    })))
}

/// LUS4021: a call that is no term written where nothing is counted, with
/// the call and where it stands (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// Copies the source text of the call, linear in its length, and makes one
/// diagnostic.
///
/// # Called by
///
/// [`in_code`], `crate::block::bound_part_use`.
pub(crate) fn action_not_in_code<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> ElabError<'r> {
    let loc = ctx.expr_loc(expr);
    let call = source_of(ctx, expr).unwrap_or_default();
    let call = call.split_whitespace().collect::<Vec<&str>>().join(" ");
    let stands = ctx.erased_as().text();
    ElabError::of(
        Diagnostic::new(
            codes::ACTION_WHERE_NOTHING_IS_COUNTED,
            loc,
            format!(
                "`{call}` stands in {stands}: a call that is no term stands in code only; bind it where the program runs, and name what it gives"
            ),
        )
        .with_data("call", Data::str(call))
        .with_data("where", Data::str(stands)),
    )
}

/// LUS4021: a call that is no term in the value of a top-level definition,
/// which is the checker's: there is no code there for it to stand in
/// (`lang.md` 2.2 and rule 6 of 1.3).
///
/// # Cost
///
/// Copies the source text of the call, linear in its length, and makes one
/// diagnostic.
///
/// # Called by
///
/// `crate::hoist::once`.
pub(crate) fn action_at_top_level<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> ElabError<'r> {
    let loc = ctx.expr_loc(expr);
    let call = source_of(ctx, expr).unwrap_or_default();
    let call = call.split_whitespace().collect::<Vec<&str>>().join(" ");
    let stands = "the value of a top-level definition";
    ElabError::of(
        Diagnostic::new(
            codes::ACTION_WHERE_NOTHING_IS_COUNTED,
            loc,
            format!(
                "`{call}` stands in {stands}: nothing runs at the top level, and a call that is no term stands in code only; call it from a function"
            ),
        )
        .with_data("call", Data::str(call))
        .with_data("where", Data::str(stands)),
    )
}

/// `.Yes()`: a constructor whose entries are all left out is written bare,
/// as `.None` is (`lang.md` 2.3).
///
/// # Cost
///
/// One lookup of the constructor and a scan of its fields, linear in their
/// number.
///
/// # Called by
///
/// `crate::some::constructor`, [`call`].
pub(crate) fn bare_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ctor: lus_term::ids::CtorId,
    name: lus_syntax::ast::Ident,
    args: Range<Arg>,
) -> Elab<'r, ()> {
    if !ctx.args(args).is_empty() {
        return Ok(());
    }
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let fields = ctx.cx().store().telescope(decl.own_fields).unwrap_or(&[]);
    let written = fields.iter().any(|field| {
        matches!(
            field.role,
            Role::Named | Role::Positional | Role::Written { .. }
        )
    });
    if written {
        return Ok(());
    }
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    let mut diagnostic = entry_diagnostic(
        loc,
        &format!(".{text}"),
        format!("write `.{text}`: a constructor whose entries are all left out is written bare"),
        "write it bare",
    );
    // `.Yes()` means `.Yes`: the fix takes the `()` off, and the definition
    // is checked as it is written.
    let source = ctx.session().sources.text(loc.file);
    let after = name.span.end as usize;
    if source.get(after..after.saturating_add(2)) == Some("()") {
        let parentheses = Span::new(name.span.end, name.span.end.saturating_add(2));
        diagnostic = diagnostic.with_edit(ctx.loc_of_span(parentheses), "");
        ctx.spell(diagnostic);
        return Ok(());
    }
    Err(ElabError::of(diagnostic))
}

/// The name of what is called, for the messages: a name, the last field of
/// a path, or `self`.
fn callee_name<'r>(ctx: &Ctx<'_, 'r>, callee: ExprId) -> Option<String> {
    match ctx.expr(callee) {
        Expr::Name(name) => Some(ctx.text(name.sym).to_string()),
        Expr::Path { field, .. } => Some(ctx.text(field.sym).to_string()),
        Expr::SelfFn => Some("self".to_string()),
        _ => None,
    }
}

/// Whether a call stands inside the body of what it calls: through `self`,
/// a label, or a name of the definition's cycle of forward declarations
/// (`lang.md` 2.2 and 2.3). Such a call asks the checker for a default it
/// leaves out.
fn from_inside<'r>(ctx: &Ctx<'_, 'r>, callee: ExprId, fun: TermId) -> bool {
    let local = match ctx.expr(callee) {
        Expr::SelfFn => return true,
        Expr::Name(name) => ctx.lookup_local(name.sym),
        _ => None,
    };
    if let Some(at) = local
        && let Some(found) = ctx.local(at)
    {
        return matches!(
            found.kind,
            LocalKind::SelfFunction(_) | LocalKind::SelfLoop(_)
        );
    }
    let Some(Term::Global(global, ..)) = ctx.cx().store().term(fun) else {
        return false;
    };
    let Some(definition) = ctx.definition() else {
        return false;
    };
    if definition.global == Some(global) {
        return true;
    }
    let Some(item) = ctx.item_of_global(global) else {
        return false;
    };
    if item.module != definition.item.module {
        return false;
    }
    let items = ctx.session().items(item.module);
    let cycle_of = |at: u32| items.get(at as usize).and_then(|one| one.cycle);
    cycle_of(item.index).is_some() && cycle_of(item.index) == cycle_of(definition.item.index)
}

/// Puts in the casts of `lang.md` 3.4 that the arguments put off.
///
/// An argument whose type differed from the one its binder asked for waited
/// for the others, because one of them may be what fixes an unknown the two
/// types hold. They are all checked by now, so each waiting cast is looked at
/// again, and the unknown that stood for the value is solved with the cast, or
/// with the value as it was written. One whose two types are still not known
/// waits for a call outside this one.
fn drain_casts<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, ()> {
    let mut again = Vec::new();
    let mut owed = None;
    for waiting in ctx.take_deferred_casts(from) {
        match equal_types::settle(ctx, waiting, Settle::Again) {
            Ok(Settled::Done) => {}
            Ok(Settled::Waits(cast)) => again.push(*cast),
            Err(error) => owed = owed.or(Some(error)),
        }
    }
    // The ones that wait again are put back in the order they were made, so
    // that a call outside this one sees them as this one did.
    for cast in again {
        ctx.defer_cast(cast);
    }
    match owed {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// True when the callee is the name of the enclosing `loop`, which is the one
/// place that name may stand (`lang.md` 2.14).
fn calls_a_loop<'r>(ctx: &Ctx<'_, 'r>, callee: ExprId) -> bool {
    let found = match ctx.expr(callee) {
        Expr::Name(name) => ctx.lookup_local(name.sym),
        Expr::SelfFn => ctx.lookup_self(),
        _ => None,
    };
    let Some(at) = found else {
        return false;
    };
    ctx.local(at)
        .is_some_and(|local| matches!(local.kind, LocalKind::SelfLoop(_)))
}

/// How a call reads its entries, beyond the binders it matches them to.
///
/// # Invariants
///
/// `inside`, `constructor` and `tuple` are set by the caller that knows what is
/// called; [`OneEntry`] is `No` unless `tuple` is.
#[derive(Clone, Debug, Default)]
pub struct Call {
    /// Whether what is called runs, which decides how its entries are
    /// written. `None` reads it off the roles: a telescope with a named
    /// binder is a runtime callee's, any other an erased callee's.
    pub callee: Option<Callee>,
    /// The name of what is called, for the messages.
    pub name: Option<String>,
    /// What is called, when it is a declared name: whether a token given
    /// to it comes back at its address is read off it.
    pub global: Option<lus_term::ids::GlobalId>,
    /// True for a call from inside the definition's own body: through `self`,
    /// a label or a name of its cycle of forward declarations. A binder with
    /// a default it leaves out is asked of the checker (`lang.md` 2.3).
    pub inside: bool,
    /// Whether the entries are the one entry of a tuple value, and how it is
    /// written (`lang.md` 2.3 and 2.13).
    pub one_entry: OneEntry,
    /// True when what is called is a constructor: its entries are the
    /// fields of the value it builds, each counted at the class the field
    /// is held at there (`lang.md` 2.4).
    pub constructor: bool,
    /// True when the entries are those of a tuple value: a token left out
    /// is a found field of the tuple (`lang.md` 2.5).
    pub tuple: bool,
    /// True when the checker makes the call, as the search builds a token
    /// (`lang.md` 4.6): it leaves out what it does not give, and a binder a
    /// call writes is found there by its class, with no error.
    pub made: bool,
}

/// The one entry of a tuple value. It gives one field of the tuple, of any
/// role, and the others are left out.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum OneEntry {
    /// The entries are no tuple value of one entry.
    #[default]
    No,
    /// `(name)`: the field `name` is the variable `name`.
    Bare,
    /// `(name = e)`. `(name = name)` there is written `(name)`.
    Named,
}

/// Matches the fields of a constructor to its entries. What they write is
/// decided by the class of the constructor's type at its own parameters, as
/// its roles were (`lang.md` 2.3 and 2.4): `.Yes(proof = p)` of a `free type`
/// is a runtime callee's entry although every field is implicit.
///
/// # Cost
///
/// One [`match_entries`] over the fields of the constructor, after reading the
/// class of its type former once.
///
/// # Called by
///
/// `crate::inductive::apply_constructor`.
pub fn match_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: lus_term::ids::TypeConId,
    binders: &Binders<'r>,
    args: &[Arg],
    origin: Origin,
    between: Option<Between<'_, 'r>>,
    made: bool,
) -> Elab<'r, Matched<'r>> {
    let call = Call {
        callee: Some(Callee::of_class(crate::roles::former_class(ctx, type_con)?)),
        constructor: true,
        made,
        ..Call::default()
    };
    match_entries(
        ctx,
        binders,
        args,
        origin,
        "this constructor",
        &call,
        between,
    )
}

/// Matches the entries of a tuple value to its tuple type. A tuple type with a
/// written class is the callee of that class; otherwise a runtime field makes
/// it a runtime callee, whose runtime fields are named (`lang.md` 2.3 and
/// 2.13).
///
/// # Cost
///
/// One [`match_entries`] over the fields of the tuple type.
///
/// # Called by
///
/// `crate::tuple::check_tuple`, `crate::tokens::found_result`,
/// `crate::tokens::build`.
pub fn match_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    class: Option<lus_term::ids::Class>,
    binders: &Binders<'r>,
    args: &[Arg],
    origin: Origin,
    (bare, made): (bool, bool),
) -> Elab<'r, Matched<'r>> {
    let call = Call {
        callee: class.map(|class| Callee::of_class(class.into())),
        one_entry: match (args.len() == 1, bare) {
            (true, true) => OneEntry::Bare,
            (true, false) => OneEntry::Named,
            (false, _) => OneEntry::No,
        },
        tuple: true,
        made,
        ..Call::default()
    };
    match_entries(ctx, binders, args, origin, "this tuple", &call, None)
}

/// Matches the entries of a call to a telescope, by the role each binder
/// took where the telescope was written (`lang.md` 2.3).
///
/// First the entries are read: of a runtime callee, a named binder is
/// written `name = e` or as the bare `name`, and a binder that is left out may be written `name = e` after them; of an
/// erased callee, the positional binders and the ones with a default take
/// the entries by position, and a binder that is left out may be written by
/// name after them. Then every binder takes a fresh metavariable; `between`
/// runs, which is where a call meets the expected type; the entries by name
/// of binders that may be left out are checked first, then the others in the
/// order of the declaration. An entry that takes its type from where it
/// stands waits for the others. Last, a binder with a default that the call
/// left out takes its default, checked against its type at this call.
///
/// # Cost
///
/// Reads the entries once ([`read_entries`]: a scan of the binders for each entry
/// written by name, so linear in entries times binders). Then it makes one
/// metavariable for each binder, and for each of them builds the environment
/// under the binders before it ([`Binders::under`]) and evaluates its type, so the
/// square of the number of binders. Each argument is checked once against its
/// binder type ([`given_by`]) and made equal to its metavariable, and one that
/// waits for the others is checked after them, still once. Eight more passes
/// over the binders (the requests, the units, the defaults, the lengths, the
/// holes, the keys, the classes and the final naming) each read the type of
/// every binder again through `binder_type`, which rebuilds the environment of
/// that binder from the values before it: each pass is quadratic in the binders.
/// The cost of checking an argument is that of [`check`].
///
/// # Called by
///
/// [`match_leaving_out`], [`match_constructor`], [`match_tuple`],
/// `crate::loops::state_arguments`, [`call`].
pub fn match_entries<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    args: &[Arg],
    origin: Origin,
    what: &str,
    call: &Call,
    between: Option<Between<'_, 'r>>,
) -> Elab<'r, Matched<'r>> {
    match_with(ctx, binders, args, origin, what, call, between, false)
}

/// The same for a type former that leaves parameters out (`lang.md` 2.3):
/// each positional binder no entry gives is left out, and is a variable that
/// comes into scope at its place and stays there, which the caller closes
/// into the tuple type of some value of the former.
///
/// # Cost
///
/// As [`match_entries`], and in addition a [`Ctx::quote`] of the value of every
/// binder, so linear in the size of those values.
///
/// # Called by
///
/// `crate::some::former`.
pub fn match_leaving_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    args: &[Arg],
    origin: Origin,
    call: &Call,
) -> Elab<'r, Matched<'r>> {
    match_with(ctx, binders, args, origin, "this call", call, None, true)
}

/// [`match_entries`], and [`match_leaving_out`] when `leaving_out` is set.
#[allow(clippy::too_many_arguments)]
fn match_with<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    args: &[Arg],
    origin: Origin,
    what: &str,
    call: &Call,
    between: Option<Between<'_, 'r>>,
    leaving_out: bool,
) -> Elab<'r, Matched<'r>> {
    let mut list = ctx
        .cx()
        .store()
        .telescope(binders.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let declared = list.clone();
    let mut between = between;
    // A cast of `lang.md` 3.4 that one of these arguments puts off is drained
    // at the end; the ones that waited before belong to what is outside this.
    let waiting = ctx.deferred_casts();
    // The requests for a token that this call makes are asked where it ends
    // (`lang.md` 4.6).
    let asked_before = ctx.requests_len();
    // A lambda among the entries that waits for its type is asked again at
    // the end (`crate::numbers::lambdas_again`).
    let lambdas_before = ctx.lambdas_len();
    let mut plan = read_entries(ctx, &list, args, origin, what, call, leaving_out)?;
    // An entry that leaving it out gives as well is the error that says to
    // leave it out (`lang.md` 2.3). It is asked once for each call the
    // program writes, and not again inside that asking.
    let here = ctx.loc(origin);
    // A `_` whose binder stands in front has its type read off the call as
    // written, so the call checked again without an entry still reads the
    // entry through it: the call cannot tell what leaving it out gives.
    let in_front = args
        .iter()
        .any(|arg| matches!(ctx.expr(arg.value), Expr::Hole) && ctx.in_front(arg.value).is_some());
    if !ctx.probing()
        && !leaving_out
        && !call.made
        && !in_front
        && call.one_entry == OneEntry::No
        && !ctx.binder_sites().inside_a_claim(here)
    {
        let parts = (binders, list.as_slice(), args, &plan);
        if found_anyway(ctx, parts, origin, what, call, &mut between)? {
            ctx.binder_sites_mut().claimed.push(here);
        }
    }

    // Every binder takes a fresh metavariable. A binder the call leaves out
    // and the checker finds is a hole of 3.1 to 3.3 when its type is a goal
    // form (`lang.md` 2.3), and its metavariable is named after it. The
    // metavariable of a binder that runs is made in a runtime position: it
    // never takes the extra step of unification, and it is solved only by
    // what holds where the call stands, never by what a branch of an
    // argument taught (`lang.md` 2.3).
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut terms: Vec<Option<TermId>> = Vec::with_capacity(list.len());
    let mut metas: Vec<Value> = Vec::with_capacity(list.len());
    let mut running_at: Vec<bool> = Vec::with_capacity(list.len());
    // The binders a call writes though they do not run, which this call
    // leaves out: each is asked of the checker as a `= _` binder is, and
    // the call is the error that says to write it or to declare it `= _`.
    let mut asked_missing: Vec<usize> = Vec::new();
    for at in 0..list.len() {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let env = binders.under(ctx, &values)?;
        let ty = ctx.eval_in(&env, binder.ty)?;
        // A `_` in the place of a binder a call writes, which does not run,
        // asks the checker for it at this call as `= _` would (`lang.md`
        // 2.3); so does leaving it out, which is an error all the same.
        let missing = plan.missing.contains(&at);
        let hole = plan.runtime_holes.iter().any(|(hole, _)| *hole == at);
        let binder = if binder.role.is_written() && (missing || hole) {
            if let Some(slot) = list.get_mut(at) {
                found_where_left_out(slot);
            }
            if hole {
                if let Some(slot) = plan.given.get_mut(at) {
                    *slot = None;
                }
                plan.runtime_holes.retain(|(place, _)| *place != at);
            }
            // The other fields of a tuple value of one entry are found,
            // whatever their declarations write (`lang.md` 2.13).
            if missing && !call.made && call.one_entry == OneEntry::No {
                asked_missing.push(at);
            }
            list.get(at).copied().unwrap_or(binder)
        } else {
            binder
        };
        let binder = &binder;
        let left_out = plan.given.get(at).copied().flatten().is_none();
        // A positional binder of a former written with none is a variable
        // from here on: the binders after it stand under it.
        if left_out && leaving_out && binder.role == Role::Positional {
            let level = ctx.push_bound(None, binder.name, ty, Some(Mark::Erased));
            terms.push(None);
            metas.push(Value::var(level));
            values.push(Value::var(level));
            continue;
        }
        let asked = left_out && is_asked(binder, call);
        // A binder the checker finds is erased: of a runtime callee it is of
        // class `ghost` or a key, and an erased callee's are all erased
        // (`lang.md` 2.3). Its class may still wait on an unknown here.
        let was = match asked {
            true => ctx.set_erased(ErasedAs::Argument),
            false => position_of(ctx, *binder, &ty, call)?,
        };
        // An erased array is a list that carries its length (`lang.md` 2.10).
        // A key is erased at the call, and still takes a value form, the
        // array's values (2.15).
        let key = position_is_key(ctx);
        let made = match ctx.stands_erased() && !key {
            true => match crate::memory::sized_meta(ctx, &ty, origin) {
                Ok(Some(made)) => Ok(made),
                Ok(None) => ctx.fresh_meta(&ty, origin),
                Err(error) => Err(error),
            },
            false => ctx.fresh_meta(&ty, origin),
        };
        let running = !asked && ctx.position() == Position::Runtime;
        ctx.set_position(was);
        let (term, value) = made?;
        if asked && let Value::Flex(meta, _) = list_of_sized(&value) {
            let slot = left_out_slot(ctx, binder, &ty, call.inside)?;
            ctx.note_left_out(*meta, slot);
        }
        terms.push(Some(term));
        metas.push(value);
        // An array written out where the program runs is named in the types
        // after it as the list of the contents of its cells (`lang.md` 2.10).
        let named = crate::content::as_named(ctx, &ty, value)?;
        values.push(named);
        running_at.push(running);
    }
    // LUS2054 is a warning. Its fix writes `= _` at each declaration where
    // those stand in the files of the run, and otherwise writes at the call
    // what the checker found, once the call is checked.
    let mut left_out_at_call = None;
    if !asked_missing.is_empty() {
        let diagnostic = left_out_written(
            ctx,
            &declared,
            &asked_missing,
            (ctx.loc(origin), LeftOutBy::Call),
        );
        match diagnostic.edits.is_empty() {
            true => left_out_at_call = Some(diagnostic),
            false => ctx.spell(diagnostic),
        }
    }

    // A `_` stands in an erased position only (`lang.md` 2.3): one given to
    // a binder whose argument does not run, as any binder of a call that
    // stands erased, is a hole like any other.
    plan.runtime_holes
        .retain(|(at, _)| running_at.get(*at).copied().unwrap_or(false));

    // The variables of the binders left out came into scope one by one, so
    // each term made on the way is written again where all of them stand.
    // A slot may be the node a request writes its answer over, so the node
    // written again is shared with no other.
    if leaving_out {
        for (slot, value) in terms.iter_mut().zip(&metas) {
            let quoted = ctx.quote(value)?;
            let store = ctx.cx_mut().store_mut();
            let (Some(node), Some(origin)) = (store.term(quoted), store.origin(quoted)) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            *slot = Some(store.add_apart(node, origin));
        }
    }

    // Unify the result with the expected type before checking arguments,
    // so that what it fixes is known to them. A result that names a binder
    // whose entry has a type of its own, a name or a call, meets it once the
    // entries are checked: that entry gives the binder its value, and where
    // the place asks for another, a cast wraps the whole call (`lang.md`
    // 3.4). An entry that takes its type from where it stands, a lambda, a
    // number or a constructor, is read against what the place fixed.
    let meets_late = plan.given.iter().enumerate().any(|(at, written)| {
        written.is_some_and(|written| !takes_its_type(ctx, written.expr))
            && crate::roles::result_mentions(ctx, list.len(), &binders.results, at)
    });
    if !meets_late && let Some(between) = between.as_mut() {
        between(ctx, &values)?;
    }

    // Hold back an argument that would have to guess its type,
    // with the binder it goes to.
    let mut later: Vec<(usize, Written)> = Vec::new();
    // The entries by name of binders a call may leave out come first, in the
    // order they were written, so that what they fix is known to the others;
    // then the others, in the order of the declaration.
    let mut sequence: Vec<(usize, Written)> = plan.first.clone();
    for (at, written) in plan.given.iter().enumerate() {
        let Some(written) = written else {
            continue;
        };
        if plan.first.iter().any(|(first, _)| *first == at) {
            continue;
        }
        sequence.push((at, *written));
    }
    // Two arguments that meet in one binder type still open follow the rule
    // of mixed operands whichever comes first (`lang.md` 2.12): the type is
    // the number they meet in before either is read against it.
    if ctx.stands_erased() {
        let mut groups: Vec<(lus_term::ids::MetaId, Value<'r>, Vec<ExprId>)> = Vec::new();
        for (at, written) in &sequence {
            let Some(binder) = list.get(*at).copied() else {
                continue;
            };
            let ty = binder_type(ctx, binders, &metas, *at, binder)?;
            let forced = ctx.force(&ty)?;
            let Value::Flex(meta, _) = forced else {
                continue;
            };
            match groups.iter_mut().find(|group| group.0 == meta) {
                Some((_, _, exprs)) => exprs.push(written.expr),
                None => groups.push((meta, forced, vec![written.expr])),
            }
        }
        for (_, ty, exprs) in groups {
            if exprs.len() < 2 {
                continue;
            }
            if let Some(number) = crate::numbers::meeting_number(ctx, &exprs)? {
                ctx.unify(origin, &number, &ty)?;
            }
        }
    }
    for (at, written) in sequence {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        // A `_` given to a binder that runs is reported once the others
        // told what it would be.
        if plan.runtime_holes.iter().any(|(hole, _)| *hole == at) {
            continue;
        }
        if waits(ctx, binders, &metas, at, written.expr, binder)?
            || waits_for_tokens(ctx, binders, &metas, at, written.expr, binder)?
        {
            later.push((at, written));
            continue;
        }
        given_by(
            ctx,
            binders,
            &metas,
            at,
            written.expr,
            &mut terms,
            binder,
            call,
        )?;
    }
    if meets_late && let Some(between) = between.as_mut() {
        between(ctx, &values)?;
    }

    // Then the ones that waited, in the order they were written, against the
    // binder types as the other arguments left them.
    later.sort_by_key(|(_, written)| written.place);
    // A lambda for a tracked function type whose type still holds an unknown
    // is checked after the tokens of the call are found (`lang.md` 2.3).
    let mut after_tokens: Vec<(usize, Written)> = Vec::new();
    for (at, written) in later {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        if waits_for_tokens(ctx, binders, &metas, at, written.expr, binder)? {
            after_tokens.push((at, written));
            continue;
        }
        given_by(
            ctx,
            binders,
            &metas,
            at,
            written.expr,
            &mut terms,
            binder,
            call,
        )?;
    }

    // A default the call left out is put in once the other entries are
    // known, and checked against its binder's type at this call. A binder
    // of a counted callee that has a default is implicit, and unification
    // comes first for it (`lang.md` 2.3): its default waits for the search.
    // Of an erased callee, a binder that the entries or the expected type
    // fixed already is implicit, and unification came first for it too.
    // A binder of a trait of operations at a number of the language, left
    // out, takes the number's instance, after unification and before a
    // default; one whose number is still an unknown takes no default
    // (`lang.md` 4.7).
    let left_out_now: Vec<bool> = plan.given.iter().map(Option::is_none).collect();
    let table_waits = fill_from_table(ctx, binders, &list, &metas, &left_out_now, origin, false)?;
    let counted = kind_of(&list, call) == Callee::Runtime;
    if !call.inside && !counted {
        for (at, binder) in list.iter().enumerate() {
            let (Some(default), None) = (
                binder.default.given(),
                plan.given.get(at).copied().flatten(),
            ) else {
                continue;
            };
            if table_waits.contains(&at) {
                continue;
            }
            let Some(meta) = metas.get(at) else {
                continue;
            };
            if !matches!(ctx.force(meta)?, Value::Flex(..)) {
                continue;
            }
            let value = default_here(ctx, binders, &list, &metas, at, default, origin)?;
            ctx.unify(origin, &value, meta)?;
        }
    }
    let left_out: Vec<bool> = plan.given.iter().map(Option::is_none).collect();
    build_units(ctx, binders, &list, &metas, &left_out, origin)?;
    // A `_` in the place of a binder asks the checker as a binder left out
    // does (`lang.md` 2.3).
    let asked_of_checker: Vec<bool> = plan
        .given
        .iter()
        .map(|written| written.is_none_or(|written| matches!(ctx.expr(written.expr), Expr::Hole)))
        .collect();
    // A goal of a binder left out is read where the statement stands, before
    // the call takes the tokens it asks: a pair of tokens it names is stated
    // in front of the statement, and the call takes them as the pair gives
    // them back (`lang.md` 4.6).
    pairs_before_requests(ctx, binders, &list, (&metas, &plan.given), origin, call)?;
    // A token the call leaves out is asked of the tokens in scope, now that
    // the other entries fixed what they fix (`lang.md` 2.3 and 4.6). What the
    // token found fixes is known to the slots decided below.
    requests(
        ctx,
        binders,
        &list,
        (&metas, &terms, &asked_of_checker),
        origin,
        call,
    )?;
    crate::tokens::settle_call(ctx, asked_before)?;
    // What the tokens found fixed is known to the lambdas that waited for
    // it. A request of such a lambda is asked inside its body, and is no
    // request of this call.
    for (at, written) in after_tokens {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        given_by(
            ctx,
            binders,
            &metas,
            at,
            written.expr,
            &mut terms,
            binder,
            call,
        )?;
    }
    let every = vec![true; list.len()];
    left_out_lengths(
        ctx, binders, &list, &mut metas, &mut terms, &every, origin, call,
    )?;
    for (value, carried) in values.iter_mut().zip(&metas) {
        if let Value::Rigid(Head::Form(form), spine) = carried
            && spine.is_empty()
            && matches!(&**form, lus_core::value::FormValue::Sized(..))
        {
            *value = *carried;
        }
    }
    // The default of an implicit binder is what the call gets where nothing
    // fixed the binder: no argument, no token found and no expected type
    // (`lang.md` 2.3). The default of an erased one goes in where the
    // statement ends: a hypothesis that answers a proposition of the call
    // may fix it first. A binder of the table whose number is still an
    // unknown waits for it to the end of the definition, and takes no
    // default (`lang.md` 4.7).
    let table_waits = fill_from_table(ctx, binders, &list, &metas, &left_out, origin, true)?;
    if !call.inside && counted {
        for (at, binder) in list.iter().enumerate() {
            let (Some(default), true) = (binder.default.given(), left_out.get(at) == Some(&true))
            else {
                continue;
            };
            if table_waits.contains(&at) {
                continue;
            }
            let Some(meta) = metas.get(at) else {
                continue;
            };
            let Value::Flex(id, _) = ctx.force(meta)? else {
                continue;
            };
            if ctx.cx().metas().mode(id) == Some(MetaMode::Erased) {
                ctx.defer_default(DeferredDefault {
                    scope: ctx.scope(),
                    binders: binders.clone(),
                    list: list.clone(),
                    metas: metas.clone(),
                    at,
                    default,
                    origin,
                    floor: asked_before,
                });
                continue;
            }
            let value = default_here(ctx, binders, &list, &metas, at, default, origin)?;
            ctx.unify(origin, &value, meta)?;
        }
        build_units(ctx, binders, &list, &metas, &left_out, origin)?;
    }
    // A slot the entries left open whose type is a goal form, now that the
    // other entries fixed what they fix, is decided by 3.1 to 3.3 as a hole
    // is (`lang.md` 2.3).
    for (at, binder) in list.iter().enumerate() {
        if !is_asked(binder, call) || plan.given.get(at).copied().flatten().is_some() {
            continue;
        }
        let Some(meta) = metas.get(at) else {
            continue;
        };
        if !matches!(ctx.force(meta)?, Value::Flex(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, &metas, at, *binder)?;
        if crate::holes::decides_a_hole(ctx.cx(), &ty, 0).is_none() {
            // A proof that a cell is full is decided by the steps of the
            // contents once the tokens the call asks are found, as the one
            // of a read is (`lang.md` 3.1).
            if crate::memory::is_full(ctx, &ty)? {
                let mut types = Vec::with_capacity(list.len());
                for (place, one) in list.iter().enumerate() {
                    types.push(binder_type(ctx, binders, &metas, place, *one)?);
                }
                let made = Applied {
                    term: terms.get(at).copied().flatten().ok_or(CoreError::BadId)?,
                    result: ty,
                    binders: list.clone(),
                    values: metas.clone(),
                    types,
                };
                ctx.note_pending_full(made, origin);
            }
            continue;
        }
        let meta = ctx.force(meta)?;
        ctx.hole_for_left_out(&meta, &ty, origin)?;
    }
    drain_casts(ctx, waiting)?;
    hold_keys(ctx, (binders, counted), &list, &metas, &mut terms, origin)?;
    if let Some((at, hole)) = plan.runtime_holes.first() {
        return Err(runtime_hole(ctx, &list, &metas, *at, *hole));
    }
    let given_at: Vec<Option<ExprId>> = plan
        .given
        .iter()
        .map(|written| written.map(|written| written.expr))
        .collect();
    note_class_checks(ctx, binders, &list, &metas, &terms, &given_at, origin)?;
    let terms = terms.into_iter().flatten().collect::<Vec<TermId>>();
    if terms.len() != list.len() {
        return Err(ElabError::Core(CoreError::Arity));
    }
    // A type that was an unknown when the binder came is known now: an
    // array written out where the program runs is named in the result as
    // the list of the contents of its cells (`lang.md` 2.10). A key is
    // named so too: its value form is an array of values, held in the
    // program, and a type reads it as the list of its full cells
    // (`lang.md` 2.10, 2.15).
    for (at, binder) in list.iter().enumerate() {
        if running_at.get(at) != Some(&true) && !binder.key {
            continue;
        }
        let env = binders.under(ctx, values.get(..at).unwrap_or(&[]))?;
        let ty = ctx.eval_in(&env, binder.ty)?;
        let Some(given) = metas.get(at).cloned() else {
            continue;
        };
        let named = crate::content::as_named(ctx, &ty, given)?;
        if let Some(slot) = values.get_mut(at) {
            *slot = named;
        }
    }
    if let Some(diagnostic) = left_out_at_call {
        let found = (list.as_slice(), asked_missing.as_slice(), metas.as_slice());
        written_at_call(ctx, diagnostic, found, origin, args.is_empty())?;
    }
    crate::numbers::lambdas_again(ctx, lambdas_before)?;
    Ok(Matched {
        terms,
        values,
        given: given_at,
    })
}

/// The fix of LUS2054 at the call: each binder left out written there by
/// name with what the checker found for it, after the entries the call
/// writes, printed so that it resolves there (`lang.md` 8). With one found
/// value still unknown there is no fix, and nothing is said.
///
/// # Cost
///
/// One [`Ctx::quote`] and one zonk check of each value found, and one
/// [`Ctx::show`] of each.
fn written_at_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    mut diagnostic: Diagnostic,
    (list, missing, metas): (&[Binder], &[usize], &[Value<'r>]),
    origin: Origin,
    no_entry: bool,
) -> Elab<'r, ()> {
    let names = ctx.names();
    let mut texts = Vec::with_capacity(missing.len());
    for at in missing {
        let (Some(binder), Some(value)) = (list.get(*at), metas.get(*at)) else {
            return Ok(());
        };
        let quoted = ctx.quote(value)?;
        let depth = ctx.depth();
        let quoted = zonk(ctx.cx_mut(), depth, quoted)?;
        if lus_core::zonk::has_unsolved_meta(ctx.cx(), quoted).is_some() {
            return Ok(());
        }
        let value = ctx.eval(quoted)?;
        let shown = ctx.show(&value, &names);
        texts.push(format!("{} = {shown}", ctx.text_of(binder.name)));
    }
    let loc = ctx.loc(origin);
    let source = ctx.session().sources.text(loc.file);
    let end = loc.span.end as usize;
    if end == 0 || source.get(end.saturating_sub(1)..end) != Some(")") {
        return Ok(());
    }
    let at = lus_diag::span::Span::empty(loc.span.end.saturating_sub(1));
    let joined = texts.join(", ");
    let inserted = match no_entry {
        true => joined,
        false => format!(", {joined}"),
    };
    diagnostic = diagnostic.with_edit(ctx.loc_of_span(at), inserted);
    ctx.spell(diagnostic);
    Ok(())
}

/// A binder a call writes, which does not run, read as one declared `= _`
/// where a call leaves it out: as its class found it before a declaration
/// said so, a token by the search and any other by what finds a `= _`
/// binder (`lang.md` 2.3). The declaration read the class of the binder,
/// which says whether it is a token: at the call its type may wait on an
/// unknown still.
///
/// # Cost
///
/// Constant.
pub(crate) fn found_where_left_out(binder: &mut Binder) {
    binder.role = match binder.role {
        Role::Written { token: true } => Role::Found,
        _ => Role::Implicit,
    };
}

/// What leaves out the binders of LUS2054.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LeftOutBy {
    /// A call, which gives no entry for them.
    Call,
    /// A lambda, which lists the binders of its type as if they were left
    /// out.
    Lambda,
}

/// LUS2054: a call or a lambda that leaves out binders a call writes, which
/// do not run (`lang.md` 2.3). Each is read as if it were declared `= _`
/// ([`found_where_left_out`]), so one run reports every such place, and the
/// fix writes that `= _` at each declaration: the declarations of the
/// binders the checker copies, as those of the future of an async function,
/// keep the places of the binders they copy.
///
/// # Cost
///
/// Linear in the binders left out: the text of each name, and one
/// [`crate::edits::declared`] of each, which reads the source of its
/// declaration.
pub(crate) fn left_out_written<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &[Binder],
    missing: &[usize],
    (loc, by): (Loc, LeftOutBy),
) -> Diagnostic {
    let names: Vec<String> = missing
        .iter()
        .filter_map(|at| list.get(*at))
        .map(|binder| ctx.text_of(binder.name))
        .collect();
    let first = names.first().cloned().unwrap_or_default();
    let message = match (by, names.as_slice()) {
        (LeftOutBy::Call, [_]) => format!(
            "missing `{first} = ...`: `{first}` does not run, and its declaration writes no `= _`; write it, or write `= _` where it is declared"
        ),
        (LeftOutBy::Call, _) => format!(
            "missing {}: they do not run, and their declarations write no `= _`; write them, or write `= _` where they are declared",
            names
                .iter()
                .map(|name| format!("`{name} = ...`"))
                .collect::<Vec<String>>()
                .join(", ")
        ),
        (LeftOutBy::Lambda, _) => format!(
            "this lambda leaves out {}: a call writes them, and their declarations write no `= _`; list them, or write `= _` where they are declared",
            names
                .iter()
                .map(|name| format!("`{name}`"))
                .collect::<Vec<String>>()
                .join(", ")
        ),
    };
    let mut diagnostic = Diagnostic::new(codes::LEFT_OUT_WITH_NO_FOUND_DEFAULT, loc, message)
        .with_data(
            "binders",
            Data::List(names.iter().map(|name| Data::str(name.as_str())).collect()),
        );
    let mut edits = Vec::new();
    for at in missing {
        let found = list
            .get(*at)
            .and_then(|binder| crate::edits::declared(ctx, binder));
        match found {
            Some(declared) if declared.default.is_none() => edits.push(declared.add_found()),
            _ => {
                edits.clear();
                break;
            }
        }
    }
    // A declaration in a file the run does not name is no file a fix writes
    // (`lang.md` 8).
    if !edits
        .iter()
        .all(|edit: &lus_diag::diagnostic::Edit| ctx.session().is_named(edit.loc.file))
    {
        edits.clear();
    }
    diagnostic.edits = edits;
    diagnostic
}

/// LUS2052: the entries a call writes that leaving out gives as well
/// (`lang.md` 2.3): a `= _` binder the checker finds there, or a default's
/// own value. Each entry is tried left out with those found so before it,
/// so that the fixes of all of them may be made at once. Says whether one
/// was found. The call is
/// elaborated again without them and taken back; what it found is compared
/// with what is written, by conversion with nothing solved. A binder the
/// table fills is the spelling of `crate::numbers` (LUS2046) and is not
/// asked here.
fn found_anyway<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (binders, list, args, plan): (&Binders<'r>, &[Binder], &[Arg], &Plan),
    origin: Origin,
    what: &str,
    call: &Call,
    between: &mut Option<Between<'_, 'r>>,
) -> Elab<'r, bool> {
    // A lambda is checked when what its type needs is known, so leaving an
    // entry out may move it, and what it finds with it: such a call is not
    // asked.
    if args
        .iter()
        .any(|arg| matches!(ctx.expr(arg.value), Expr::Lambda { .. }))
    {
        return Ok(false);
    }
    // The search answers a token where the statement ends, past what one
    // call shows, so a call that leaves a token to it is not asked; nor is
    // a call that leaves out a binder it writes, which is an error already.
    // A call whose result is a type stands in a type, where a `match` on a
    // value of it refines the terms the type writes, and the term the
    // checker finds is another term of the same value: it is not asked
    // either.
    if list.iter().any(|binder| binder.role == Role::Found)
        || !plan.missing.is_empty()
        || binders
            .results
            .iter()
            .any(|result| crate::roles::ends_in_sort(ctx, *result))
    {
        return Ok(false);
    }
    let asked = args.iter().enumerate().any(|(place, arg)| {
        arg.name.is_some()
            && plan
                .given
                .iter()
                .position(|written| written.is_some_and(|written| written.place == place))
                .and_then(|at| list.get(at))
                .is_some_and(|binder| matches!(binder.role, Role::Implicit | Role::Defaulted))
    });
    if !asked {
        return Ok(false);
    }
    // What the call gives each binder as it is written: an entry left out
    // has to leave every other binder the same local, so that no token
    // the search takes changes with it.
    let reference = ctx.probe(|ctx| {
        let was = ctx.set_probing(true);
        let again = between
            .as_mut()
            .map(|between| &mut **between as Between<'_, 'r>);
        let locals = match match_with(ctx, binders, args, origin, what, call, again, false) {
            Ok(matched) => locals_of(ctx, &matched.values).ok(),
            Err(_) => None,
        };
        ctx.set_probing(was);
        locals
    });
    let Some(reference) = reference else {
        return Ok(false);
    };
    let mut dropped: Vec<usize> = Vec::new();
    for (place, arg) in args.iter().enumerate() {
        let Some(name) = arg.name else {
            continue;
        };
        if matches!(ctx.expr(arg.value), Expr::Hole) {
            continue;
        }
        let Some(at) = plan
            .given
            .iter()
            .position(|written| written.is_some_and(|written| written.place == place))
        else {
            continue;
        };
        let Some(binder) = list.get(at).copied() else {
            continue;
        };
        // A token named where the search would find it is taken at its place
        // and not where the call ends, so a token entry is not asked.
        if !matches!(binder.role, Role::Implicit | Role::Defaulted) {
            continue;
        }
        let kept: Vec<Arg> = args
            .iter()
            .enumerate()
            .filter(|(other, _)| *other != place && !dropped.contains(other))
            .map(|(_, arg)| *arg)
            .collect();
        let gives = ctx.probe(|ctx| {
            let was = ctx.set_probing(true);
            let again = between
                .as_mut()
                .map(|between| &mut **between as Between<'_, 'r>);
            let gives = leaving_out_gives(
                ctx,
                (binders, list, &kept),
                (origin, what, call, again),
                (at, arg.value),
                &reference,
            );
            ctx.set_probing(was);
            gives.unwrap_or(None)
        });
        let Some(gives) = gives else {
            continue;
        };
        dropped.push(place);
        let text = ctx.text(name.sym).to_string();
        let message = match gives {
            Gives::Default => format!("`{text}` is given its default: leave it out"),
            Gives::Found => format!("`{text}` is what the checker finds here: leave it out"),
        };
        let entry = crate::edits::entry_span(ctx, arg);
        let mut diagnostic = Diagnostic::new(
            codes::ENTRY_THAT_LEAVING_OUT_GIVES,
            ctx.loc_of_span(entry),
            message,
        )
        .with_data("binder", Data::str(text));
        if let Some(edit) = without_entries(ctx, (list, args, plan), &dropped, place, call) {
            diagnostic.edits.push(edit);
        }
        ctx.spell(diagnostic);
    }
    Ok(!dropped.is_empty())
}

/// The edit that takes the entry at `place` out of a call. A tuple value
/// left with one entry by position is that entry by name, `(name = e)`,
/// since `(e)` groups (`lang.md` 2.13).
fn without_entries<'r>(
    ctx: &Ctx<'_, 'r>,
    (list, args, plan): (&[Binder], &[Arg], &Plan),
    dropped: &[usize],
    place: usize,
    call: &Call,
) -> Option<lus_diag::diagnostic::Edit> {
    let left: Vec<usize> = (0..args.len())
        .filter(|other| !dropped.contains(other))
        .collect();
    if let ([only], true) = (left.as_slice(), call.tuple)
        && let Some(arg) = args.get(*only)
        && arg.name.is_none()
    {
        let at = plan
            .given
            .iter()
            .position(|written| written.is_some_and(|written| written.place == *only))?;
        let name = ctx.text_of(list.get(at)?.name);
        let value = crate::edits::value_text(ctx, arg)?;
        let texts: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(other, arg)| match other == *only {
                true => Some(format!("{name} = {value}")),
                false => crate::edits::entry_text(ctx, arg),
            })
            .collect::<Option<Vec<String>>>()?;
        // The whole list is written again, and the entries taken out are
        // left out of it: the fix of each is the same edit.
        let kept: Vec<String> = texts
            .iter()
            .enumerate()
            .filter(|(other, _)| left.contains(other))
            .map(|(_, text)| text.clone())
            .collect();
        let first = crate::edits::entry_span(ctx, args.first()?).start;
        let last = crate::edits::entry_span(ctx, args.last()?).end;
        return Some(lus_diag::diagnostic::Edit {
            loc: ctx.loc_of_span(Span::new(first, last)),
            replacement: kept.join(", "),
        });
    }
    crate::edits::without_entry(ctx, args, place)
}

/// The local each binder of a call stands for, where it stands for one.
fn locals_of<'r>(ctx: &Ctx<'_, 'r>, values: &[Value<'r>]) -> Elab<'r, Vec<Option<Lvl>>> {
    values
        .iter()
        .map(|value| {
            Ok(match ctx.force(value)? {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(level),
                _ => None,
            })
        })
        .collect()
}

/// How a call that leaves an entry out gives its binder what the entry
/// wrote.
#[derive(Clone, Copy)]
enum Gives {
    /// The binder was left open, and its default is what it gets.
    Default,
    /// The checker found it.
    Found,
}

/// How the call, elaborated with `kept` for its entries, gives the binder at
/// `at` the value `written` stands for, where it does, and every other
/// binder the local `reference` says the call as written gives it. Where the
/// call ends with the binder open and a default for it, the default is what
/// it gets. A binder whose type is a trait of the table is the spelling of
/// `crate::numbers` and gives none.
fn leaving_out_gives<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (binders, list, kept): (&Binders<'r>, &[Binder], &[Arg]),
    (origin, what, call, between): (Origin, &str, &Call, Option<Between<'_, 'r>>),
    (at, written): (usize, ExprId),
    reference: &[Option<Lvl>],
) -> Elab<'r, Option<Gives>> {
    let Some(binder) = list.get(at).copied() else {
        return Ok(None);
    };
    let matched = match match_with(ctx, binders, kept, origin, what, call, between, false) {
        Ok(matched) => matched,
        Err(_) => return Ok(None),
    };
    let locals = locals_of(ctx, &matched.values)?;
    let others_same = locals
        .iter()
        .zip(reference)
        .enumerate()
        .all(|(other, (one, two))| other == at || one == two);
    if !others_same {
        return Ok(None);
    }
    let before = matched.values.get(..at).unwrap_or_default();
    let env = binders.under(ctx, before)?;
    let ty = ctx.eval_in(&env, binder.ty)?;
    if crate::table::is_trait(ctx, &ty)? {
        return Ok(None);
    }
    let Some(found) = matched.values.get(at).copied() else {
        return Ok(None);
    };
    let mut found = ctx.force(&found)?;
    let mut gives = Gives::Found;
    if matches!(found, Value::Flex(..)) {
        let Some(default) = binder.default.given().filter(|_| !call.inside) else {
            return Ok(None);
        };
        found = default_here(ctx, binders, list, &matched.values, at, default, origin)?;
        gives = Gives::Default;
    }
    let was = ctx.set_erased(ErasedAs::Argument);
    let term = check(ctx, written, &ty);
    ctx.set_position(was);
    let Ok(term) = term else {
        return Ok(None);
    };
    let written = ctx.eval(term)?;
    Ok(converts_as_is(ctx, &found, &written)?.then_some(gives))
}

/// Whether what is called is a counted callee or an erased one: what the
/// call says, or else what the roles say, since a telescope with a named or
/// a found binder is a counted callee's (`lang.md` 2.3).
fn kind_of(list: &[Binder], call: &Call) -> Callee {
    call.callee.unwrap_or_else(|| {
        let counted = list.iter().any(|binder| {
            matches!(
                binder.role,
                Role::Named | Role::Found | Role::Written { .. }
            )
        });
        match counted {
            true => Callee::Runtime,
            false => Callee::Erased,
        }
    })
}

/// Builds each binder the call leaves out whose type is `Unit` at this
/// call: the checker gives it `.Unit`, the one value of `Unit`, an implicit
/// binder and one that a mark holds `tracked` alike (`lang.md` 2.3).
fn build_units<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    left_out: &[bool],
    origin: Origin,
) -> Elab<'r, ()> {
    let Some(unit) = ctx.cx().signature().builtins().type_con(Known::PreludeUnit) else {
        return Ok(());
    };
    let only = ctx
        .cx()
        .signature()
        .type_con(unit)
        .map(|decl| decl.ctors.clone());
    let Some(&[ctor]) = only.as_deref() else {
        return Ok(());
    };
    for (at, binder) in list.iter().enumerate() {
        if left_out.get(at) != Some(&true) {
            continue;
        }
        let Some(meta) = metas.get(at) else {
            continue;
        };
        // An unknown seen through to a value that is no call is solved, as
        // forcing it says, and nothing it was solved to is run.
        let seen = force_at_with(ctx.cx(), *meta, 0, Unfolding::No)?;
        if !matches!(seen, Value::Flex(..) | Value::Unfold(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        let is_unit = matches!(
            ctx.force(&ty)?,
            Value::TypeCon(id, ref args, ..) if id == unit && args.is_empty()
        );
        // A binder of a type known and other than `Unit` is left as it is
        // whatever its unknown holds, so a call its unknown was solved to,
        // as one of a lemma, is not run: the call reads nothing of the
        // lemma's proof.
        if !is_unit && crate::equal_types::is_known(ctx, &ty)? {
            continue;
        }
        if !matches!(ctx.force(meta)?, Value::Flex(..)) {
            continue;
        }
        if is_unit {
            let value =
                lus_core::make::ctor_value(ctx.cx(), ctor, ctx.cx().region().run(Vec::new()));
            ctx.unify(origin, &value, meta)?;
        } else {
            // The type waits for an unknown, as the sign of an operation
            // on literals does: it may be `Unit` once the definition fixed
            // it.
            ctx.note_pending_unit(*meta, ty, origin);
        }
    }
    Ok(())
}

/// The default of an erased binder that a call left out, put off until the
/// end of its statement (`lang.md` 2.3).
///
/// # Invariants
///
/// `list` and `metas` have one entry for each binder of the callee, and `at`
/// indexes both; `scope` is the scope the call stood in, which
/// [`put_in_defaults`] enters again before it reads the default.
#[derive(Clone)]
pub struct DeferredDefault<'r> {
    /// The scope the call stands in.
    scope: crate::ctx::Scope<'r>,
    /// The binders of the callee.
    binders: Binders<'r>,
    /// Each binder.
    list: Vec<Binder>,
    /// What stands for each argument of the call.
    metas: Vec<Value<'r>>,
    /// The binder whose default it is.
    at: usize,
    /// The default, under the binders before it.
    default: TermId,
    /// The call.
    origin: Origin,
    /// How many requests waited before the call: the statement that settles
    /// its requests puts the default in.
    floor: usize,
}

/// Whether a call whose requests a statement settles from `from` left a
/// default to put in.
///
/// # Cost
///
/// A scan of the deferred defaults, linear in their number.
///
/// # Called by
///
/// `crate::tokens::settle`.
pub fn defaults_wait<'r>(ctx: &Ctx<'_, 'r>, from: usize) -> bool {
    ctx.deferred_defaults().iter().any(|one| one.floor >= from)
}

/// The defaults of the calls whose requests a statement settles from
/// `from`: each binder that nothing fixed takes its default, checked
/// against its type at its call (`lang.md` 2.3).
///
/// # Cost
///
/// Splits the deferred defaults, linear in their number; for each one that is
/// due, one `default_here` (the default term evaluated under the binders before
/// it, so linear in the binders) and one unification.
///
/// # Called by
///
/// `crate::tokens::settle`.
pub fn put_in_defaults<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, ()> {
    let (now, later): (Vec<DeferredDefault>, Vec<DeferredDefault>) = ctx
        .take_deferred_defaults()
        .into_iter()
        .partition(|one| one.floor >= from);
    for one in later {
        ctx.defer_default(one);
    }
    for one in now {
        let Some(meta) = one.metas.get(one.at) else {
            continue;
        };
        if !matches!(ctx.force(meta)?, Value::Flex(..)) {
            continue;
        }
        let was = ctx.enter_scope(one.scope.clone());
        let made = default_here(
            ctx,
            &one.binders,
            &one.list,
            &one.metas,
            one.at,
            one.default,
            one.origin,
        )
        .and_then(|value| ctx.unify(one.origin, &value, meta));
        ctx.enter_scope(was);
        made?;
    }
    Ok(())
}

/// The binders left out whose type waited: each that is `Unit` now is
/// `.Unit` (`lang.md` 2.3).
///
/// # Cost
///
/// One force of the type of each binder that waited, one of its unknown for
/// each that is `Unit` now, and a unification for each of those that waits.
///
/// # Called by
///
/// `crate::literal::settle`.
pub fn settle_units<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let Some(unit) = ctx.cx().signature().builtins().type_con(Known::PreludeUnit) else {
        return Ok(());
    };
    let only = ctx
        .cx()
        .signature()
        .type_con(unit)
        .map(|decl| decl.ctors.clone());
    let Some(&[ctor]) = only.as_deref() else {
        return Ok(());
    };
    for (meta, ty, origin) in ctx.take_pending_units() {
        // The type first: an unknown of another type is left as it is, and
        // nothing it was solved to is run.
        if !matches!(ctx.force(&ty)?, Value::TypeCon(id, ref args, ..) if id == unit && args.is_empty())
        {
            continue;
        }
        if matches!(ctx.force(&meta)?, Value::Flex(..)) {
            let value =
                lus_core::make::ctor_value(ctx.cx(), ctor, ctx.cx().region().run(Vec::new()));
            ctx.unify(origin, &value, &meta)?;
        }
    }
    Ok(())
}

/// The requests of one call: each binder declared `tracked` that the call
/// leaves out, with the type it asks where the call stands, and each
/// implicit binder of a fact that the search reads (`lang.md` 4.6).
fn requests<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    (metas, terms, left): (&[Value<'r>], &[Option<TermId>], &[bool]),
    origin: Origin,
    call: &Call,
) -> Elab<'r, ()> {
    let left_out = |at: usize| left.get(at).copied().unwrap_or(true);
    // A token is taken where the program runs or is tracked. A call that
    // asks one in an erased position stands where nothing is counted, which
    // is the error of that call (rule 6 of `lang.md` 1.3).
    let counted = ctx.position() == Position::Runtime;
    let keyed =
        |at: usize, binder: &Binder| binder.role == Role::Named && former_of_a_key(ctx, list, at);
    if !list.iter().enumerate().any(|(at, binder)| {
        left_out(at) && (matches!(binder.role, Role::Found | Role::Implicit) || keyed(at, binder))
    }) {
        return Ok(());
    }
    // The unknowns of the binders this call leaves out: an argument of a
    // request that is one of them is open, and the token found fixes it.
    let mut own = Vec::new();
    for (at, meta) in metas.iter().enumerate() {
        if left_out(at)
            && let Value::Flex(meta, _) = ctx.force(meta)?
        {
            own.push(meta);
        }
    }
    let own: std::rc::Rc<[lus_term::ids::MetaId]> = own.into();
    for (at, binder) in list.iter().enumerate() {
        if !left_out(at) {
            continue;
        }
        let (Some(stands_for), Some(Some(node))) = (metas.get(at), terms.get(at)) else {
            continue;
        };
        if !matches!(ctx.force(stands_for)?, Value::Flex(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        let (fact, proposition) = match binder.role {
            Role::Found if counted => (false, false),
            Role::Named if counted && former_of_a_key(ctx, list, at) => (false, false),
            Role::Implicit if ctx.reads_fact(&ty)? => (true, false),
            Role::Implicit | Role::Positional if is_proposition(ctx, binders, list, at, &ty)? => {
                (true, true)
            }
            _ => continue,
        };
        ctx.push_request(crate::tokens::Request {
            name: ctx.text_of(binder.name),
            callee: call.name.clone(),
            back: call
                .global
                .is_some_and(|global| crate::memory::gives_back_global(ctx, global)),
            ty,
            stands_for: *stands_for,
            node: *node,
            origin,
            limit: ctx.locals_len(),
            depth: ctx.depth(),
            builds: ctx.builds(),
            within: ctx.building().map(str::to_string),
            own: own.clone(),
            fact,
            proposition,
            after: None,
            field: call.tuple && binder.role == Role::Found,
        });
    }
    Ok(())
}

/// Reads the fact of a pair of tokens for each goal of a binder that a call
/// which takes tokens leaves out, before the call asks them (`lang.md` 4.6).
/// Only a goal that no unknown stands in is read here: one with an unknown
/// waits for what the tokens found fix, and is read where it is decided.
fn pairs_before_requests<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    (metas, given): (&[Value<'r>], &[Option<Written>]),
    origin: Origin,
    call: &Call,
) -> Elab<'r, ()> {
    let left_out = |at: usize| given.get(at).copied().flatten().is_none();
    let takes_tokens = list
        .iter()
        .enumerate()
        .any(|(at, binder)| left_out(at) && binder.role == Role::Found);
    if !takes_tokens || ctx.position() != Position::Runtime {
        return Ok(());
    }
    for (at, binder) in list.iter().enumerate() {
        if !left_out(at) || !is_asked(binder, call) {
            continue;
        }
        let Some(meta) = metas.get(at) else {
            continue;
        };
        if !matches!(ctx.force(meta)?, Value::Flex(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        if crate::holes::decides_a_hole(ctx.cx(), &ty, 0).is_none() {
            continue;
        }
        let depth = ctx.depth();
        let (cx, _) = ctx.core_mut();
        if !crate::unify::mentioned_metas(cx, depth, &ty)?.is_empty() {
            continue;
        }
        crate::facts::pairs_read(ctx, &ty, origin, None)?;
    }
    Ok(())
}

/// Whether a binder that a call leaves out is a proposition of that call,
/// which a hypothesis in scope answers (`lang.md` 2.3): it is no key, its
/// type is of class `ghost` and is stated of values, and nothing else in the
/// signature mentions it, so the call has one type whatever proof it is
/// given.
///
/// # Cost
///
/// One [`crate::roles::ends_in_sort`] of the binder's type, one
/// [`crate::roles::mentioned`] over the binders of the call and its results,
/// and one [`crate::roles::states_a_fact`] of `ty`.
pub(crate) fn is_proposition<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    at: usize,
    ty: &Value<'r>,
) -> Elab<'r, bool> {
    let Some(binder) = list.get(at) else {
        return Ok(false);
    };
    if binder.key || crate::roles::ends_in_sort(ctx, binder.ty) {
        return Ok(false);
    }
    if crate::roles::mentioned(ctx, list, &binders.results, at) {
        return Ok(false);
    }
    if !crate::roles::states_a_fact(ctx, ty, 0)? {
        return Ok(false);
    }
    Ok(crate::roles::class_here(ctx, ty)? == lus_core::class::Class4::Zero)
}

/// An entry of a call that the checker writes itself: the binder it gives,
/// by its name, and what it gives it.
pub enum Entry<'r> {
    /// A term that is elaborated already, with its type.
    Term(TermId, Value<'r>),
    /// An expression of the source, checked against the type of the binder.
    Expr(ExprId),
}

/// What a call that the checker writes itself made.
///
/// # Invariants
///
/// `binders`, `values` and `types` have one entry for each binder, in order.
#[derive(Clone)]
pub struct Applied<'r> {
    /// The call, with every argument.
    pub term: TermId,
    /// Its type.
    pub result: Value<'r>,
    /// The binders, in order.
    pub binders: Vec<Binder>,
    /// The argument of each binder.
    pub values: Vec<Value<'r>>,
    /// The type of each binder at this call.
    pub types: Vec<Value<'r>>,
}

impl<'r> Applied<'r> {
    /// The argument of the binder of that name, and its type at this call.
    ///
    /// # Cost
    ///
    /// A scan of the binders that reads the name of each as text, so linear in
    /// their number, with a string made for each.
    ///
    /// # Called by
    ///
    /// `crate::memory::full`, `crate::memory::pending_full`,
    /// `crate::memory::length_of_cells`.
    pub fn argument(&self, ctx: &Ctx<'_, 'r>, name: &str) -> Option<(Value<'r>, Value<'r>)> {
        let at = self
            .binders
            .iter()
            .position(|binder| ctx.text_of(binder.name) == name)?;
        Some((*self.values.get(at)?, *self.types.get(at)?))
    }
}

/// The argument of each key of a call that is compiled, held apart: it has
/// to be closed, which is known once the holes of the definition are
/// decided, and the core holds it with its value form once the checker has
/// computed it (`lang.md` 2.15).
///
/// A call is compiled where a counted callee stands in a position that
/// runs, outside the body of a function the checker runs. Anywhere else
/// nothing of it is compiled once per value of its keys: an erased callee,
/// as a former, is never compiled; what stands where nothing runs chooses
/// nothing; and a call in the body of a function the checker runs runs in
/// the checker, with what that run holds. Its keys are not computed.
///
/// # Called by
///
/// The calls of the source and [`apply_binders`].
fn hold_keys<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (binders, counted): (&Binders<'r>, bool),
    list: &[Binder],
    metas: &[Value<'r>],
    terms: &mut [Option<TermId>],
    origin: Origin,
) -> Elab<'r, ()> {
    if !counted || ctx.position() != Position::Runtime || ctx.checker_body() {
        return Ok(());
    }
    for (at, binder) in list.iter().enumerate() {
        if !binder.key {
            continue;
        }
        let (Some(value), Ok(ty)) = (
            metas.get(at).cloned(),
            binder_type(ctx, binders, metas, at, *binder),
        ) else {
            continue;
        };
        let loc = ctx.loc(origin);
        let name = ctx.text_of(binder.name);
        let mut node = None;
        if let Some(Some(term)) = terms.get(at).copied()
            && !is_written_value_form(ctx, term)
        {
            let at_term = ctx.cx().store().origin(term).unwrap_or(origin);
            // Until the checker has run the argument, its value is the one
            // the program holds: an array a type reads as the list of its
            // full cells, a constant `k` bound to `[a, b]`, is `[a, b]` here
            // (`lang.md` 2.10, 2.15), as the value form will be.
            let value = ctx.eval(term)?;
            let value = crate::content::as_written(ctx, &ty, value)?;
            let meanwhile = ctx.quote(&value)?;
            // The checker writes the value over this node once it has run
            // the argument, so the node is shared with no other.
            let held = ctx
                .cx_mut()
                .store_mut()
                .add_apart(Term::Const(term, meanwhile), at_term);
            if let Some(slot) = terms.get_mut(at) {
                *slot = Some(held);
            }
            node = Some(held);
        }
        ctx.note_key(crate::ctx::KeySite {
            scope: ctx.scope(),
            loc,
            name,
            value,
            node,
            ty,
        });
    }
    Ok(())
}

/// A call of a declared function of the library that the checker writes
/// itself, as a read through an address is a call of `read` (`lang.md`
/// 2.10). It is elaborated as a call of the source is: the entries are given
/// by name, every other binder is left out, a token that is left out is a
/// request asked where the call ends, and a proof that is left out is a hole
/// (`lang.md` 2.3 and 4.6). `name` is how a message names the callee.
///
/// # Cost
///
/// One [`apply_binders`] and one closing of the function type at the values: the
/// cost is that of [`apply_binders`].
///
/// # Called by
///
/// `crate::moves::as_bytes`, `crate::moves::around_cell`, `crate::moves::thaw`,
/// `crate::moves::split`.
pub fn apply_named<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: lus_term::ids::GlobalId,
    entries: &[(&str, Entry<'r>)],
    origin: Origin,
    name: &str,
) -> Elab<'r, Applied<'r>> {
    let (fun, fun_ty) = crate::generalize::mention(ctx, global, origin)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let binders = Binders::of_function(&closure);
    let given = apply_binders(ctx, &binders, entries, origin, (name, Some(global)))?;
    let range = ctx.cx_mut().store_mut().add_terms(&given.terms);
    let term = ctx.add(Term::App(fun, range), origin);
    let result = ctx.close(&closure, &given.values)?;
    Ok(Applied {
        term,
        result,
        binders: given.binders,
        values: given.values,
        types: given.types,
    })
}

/// What the binders of a telescope were given by [`apply_binders`].
///
/// # Invariants
///
/// `binders`, `terms`, `values` and `types` have one entry for each binder.
pub struct Given<'r> {
    /// The binders, in order.
    pub binders: Vec<Binder>,
    /// The argument of each binder, as a term.
    pub terms: Vec<TermId>,
    /// The argument of each binder.
    pub values: Vec<Value<'r>>,
    /// The type of each binder under the arguments before it.
    pub types: Vec<Value<'r>>,
}

/// The arguments of a telescope that the checker fills itself: the binders
/// of a declared function, or the fields of a constructor or of a tuple
/// that the checker writes (`lang.md` 4.6). The entries are given by name,
/// every other binder is left out, a token that is left out is a request
/// asked where the telescope ends, and a proof that is left out is a hole.
///
/// # Cost
///
/// For each binder, builds the environment under the ones before it and
/// evaluates its type, so the square of the number of binders, and finds its
/// entry by a scan of `entries`. Each entry given as an expression is checked
/// once. Then the passes of [`match_entries`] that apply (the units, the
/// requests, the lengths, the holes, the classes), each quadratic in the binders
/// as there.
///
/// # Called by
///
/// [`apply_named`], `crate::moves::constructed`.
pub fn apply_binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    entries: &[(&str, Entry<'r>)],
    origin: Origin,
    (name, global): (&str, Option<lus_term::ids::GlobalId>),
) -> Elab<'r, Given<'r>> {
    let list = ctx
        .cx()
        .store()
        .telescope(binders.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let call = Call {
        callee: Some(Callee::Runtime),
        name: Some(name.to_string()),
        global,
        inside: false,
        one_entry: OneEntry::No,
        constructor: false,
        tuple: false,
        made: true,
    };
    let asked_before = ctx.requests_len();
    let waiting = ctx.deferred_casts();
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut terms: Vec<Option<TermId>> = Vec::with_capacity(list.len());
    let mut types: Vec<Value> = Vec::with_capacity(list.len());
    let mut left_out: Vec<bool> = Vec::with_capacity(list.len());
    let mut running_list: Vec<bool> = Vec::with_capacity(list.len());
    let mut given_values: Vec<Value> = Vec::with_capacity(list.len());
    let mut list = list;
    for at in 0..list.len() {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let env = binders.under(ctx, &values)?;
        let ty = ctx.eval_in(&env, binder.ty)?;
        let text = ctx.text_of(binder.name);
        let given = entries.iter().find(|(entry, _)| *entry == text);
        // The checker leaves out what it does not give, whatever the
        // declaration says a call writes: a binder that does not run is
        // found by its class, a token by the search.
        if given.is_none()
            && binder.role.is_written()
            && let Some(slot) = list.get_mut(at)
        {
            found_where_left_out(slot);
        }
        let binder = &binder;
        // Whether what is given stands where the program runs.
        let running = {
            let was = position_of(ctx, *binder, &ty, &call)?;
            let running = given.is_some() && ctx.position() == Position::Runtime;
            ctx.set_position(was);
            running
        };
        let (term, value) = match given {
            Some((_, Entry::Term(term, found))) => {
                let term = crate::expr::check_against(ctx, *term, found, &ty, origin)?;
                (term, ctx.eval(term)?)
            }
            Some((_, Entry::Expr(expr))) => {
                let was = position_of(ctx, *binder, &ty, &call)?;
                let made = argument(ctx, *expr, &ty, *binder, was);
                ctx.set_position(was);
                let term = made?;
                (term, ctx.eval(term)?)
            }
            None => {
                // A binder that is left out is erased or a token: neither is
                // in the program (`lang.md` 2.3).
                let was = ctx.set_erased(ErasedAs::Argument);
                // An erased array is a list that carries its length
                // (`lang.md` 2.10).
                let made = match crate::memory::sized_meta(ctx, &ty, origin) {
                    Ok(Some(made)) => Ok(made),
                    Ok(None) => ctx.fresh_meta(&ty, origin),
                    Err(error) => Err(error),
                };
                ctx.set_position(was);
                let (term, value) = made?;
                if let Value::Flex(meta, _) = list_of_sized(&value) {
                    let slot = left_out_slot(ctx, binder, &ty, false)?;
                    ctx.note_left_out(*meta, slot);
                }
                (term, value)
            }
        };
        left_out.push(given.is_none());
        terms.push(Some(term));
        // An array written out where the program runs is named in the types
        // after it as the list of the contents of its cells (`lang.md` 2.10).
        let named = crate::content::as_named(ctx, &ty, value)?;
        values.push(named);
        given_values.push(value);
        types.push(ty);
        running_list.push(running);
    }
    // A binder of a trait of operations at a number of the language, left
    // out, takes the number's instance (`lang.md` 4.7), as in a call the
    // program writes.
    fill_from_table(ctx, binders, &list, &values, &left_out, origin, true)?;
    // A binder that is left out whose type is `Unit` at this call is
    // `.Unit` (`lang.md` 2.3): what an operation owes on one sign may be
    // nothing on the other (`lang.md` 2.11).
    build_units(ctx, binders, &list, &values, &left_out, origin)?;
    requests(
        ctx,
        binders,
        &list,
        (&values, &terms, &left_out),
        origin,
        &call,
    )?;
    crate::tokens::settle_call(ctx, asked_before)?;
    // An argument the checker writes for an array, left out or given by a
    // move, is a list that carries its length too.
    let every = vec![true; list.len()];
    left_out_lengths(
        ctx,
        binders,
        &list,
        &mut values,
        &mut terms,
        &every,
        origin,
        &call,
    )?;
    // A proof that is left out is decided as a hole is (`lang.md` 2.3).
    for (at, binder) in list.iter().enumerate() {
        if !left_out.get(at).copied().unwrap_or(false) || binder.role == Role::Found {
            continue;
        }
        let Some(meta) = values.get(at) else {
            continue;
        };
        let meta = ctx.force(meta)?;
        if !matches!(meta, Value::Flex(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, &values, at, *binder)?;
        if crate::holes::decides_a_hole(ctx.cx(), &ty, 0).is_some() {
            ctx.hole_for_left_out(&meta, &ty, origin)?;
        }
    }
    drain_casts(ctx, waiting)?;
    hold_keys(ctx, (binders, true), &list, &values, &mut terms, origin)?;
    let given_at = vec![None; list.len()];
    note_class_checks(ctx, binders, &list, &values, &terms, &given_at, origin)?;
    let terms = terms.into_iter().flatten().collect::<Vec<TermId>>();
    // A type that was an unknown when the binder came is known now.
    for at in 0..list.len() {
        if running_list.get(at) != Some(&true) {
            continue;
        }
        let (Some(ty), Some(given)) = (types.get(at).cloned(), given_values.get(at).cloned())
        else {
            continue;
        };
        let named = crate::content::as_named(ctx, &ty, given)?;
        if let Some(slot) = values.get_mut(at) {
            *slot = named;
        }
    }
    Ok(Given {
        binders: list,
        terms,
        values,
        types,
    })
}

/// The list a value stands for: the list of a list that carries its length,
/// and the value itself otherwise.
fn list_of_sized<'a, 'r>(value: &'a Value<'r>) -> &'a Value<'r> {
    match value.as_form() {
        Some(lus_core::value::FormValue::Sized(list, _)) => list,
        _ => value,
    }
}

/// Gives the argument of each binder a call left out whose type is an array
/// in an erased position the proof of the length of the list it takes
/// (`lang.md` 2.10). A key is left out for its default, which runs, and
/// owes nothing here.
#[allow(clippy::too_many_arguments)]
fn left_out_lengths<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    values: &mut [Value<'r>],
    terms: &mut [Option<TermId>],
    left_out: &[bool],
    origin: Origin,
    call: &Call,
) -> Elab<'r, ()> {
    for (at, binder) in list.iter().enumerate() {
        if !left_out.get(at).copied().unwrap_or(false) || binder.key {
            continue;
        }
        let (Some(value), Some(Some(term))) = (values.get(at).cloned(), terms.get(at).copied())
        else {
            continue;
        };
        let ty = binder_type(ctx, binders, values, at, *binder)?;
        if !matches!(ctx.force(&ty)?, Value::Array(_)) {
            continue;
        }
        let was = position_of(ctx, *binder, &ty, call)?;
        let erased = ctx.stands_erased();
        ctx.set_position(was);
        if !erased {
            continue;
        }
        let made = crate::memory::left_out_with_length(ctx, term, &value, &ty, origin)?;
        let sized = matches!(
            ctx.cx().store().term(made),
            Some(Term::Form(form))
                if matches!(ctx.cx().store().form(form), Some(lus_term::term::Form::Sized(..)))
        );
        if !sized {
            continue;
        }
        // The types after the binder name the list with its proof, which a
        // meta solved by unification does not keep.
        let carried = ctx.eval(made)?;
        if let Some(slot) = values.get_mut(at) {
            *slot = carried;
        }
        if let Some(slot) = terms.get_mut(at) {
            *slot = Some(made);
        }
    }
    Ok(())
}

/// Whether a binder a call leaves out is asked of the checker: an implicit
/// one, a default left out inside its own definition, and a positional
/// field beside the one entry of a tuple value (`lang.md` 2.3 and 2.13).
fn is_asked(binder: &Binder, call: &Call) -> bool {
    match binder.role {
        Role::Implicit => true,
        Role::Defaulted => call.inside,
        Role::Positional => call.one_entry != OneEntry::No,
        Role::Named | Role::Found | Role::Written { .. } => false,
    }
}

/// Whether the binder at `at` of `list` is of a type that is a former of a
/// key binder before it, applied or not: `state: A.State(instance)` with `A:
/// const Allocator`. Its class is that of the field's sort at every key, and
/// the key a call fixes says whether it is a token, which the call leaves
/// out and the search finds, or a value, which the call writes (`lang.md`
/// 2.3, 4.7).
///
/// # Cost
///
/// A look at two or three nodes of the binder's type, and at the binder the
/// variable names.
///
/// # Called by
///
/// `read_entries`, for a binder a call leaves out, and `requests`.
fn former_of_a_key<'r>(ctx: &Ctx<'_, 'r>, list: &[Binder], at: usize) -> bool {
    let Some(binder) = list.get(at) else {
        return false;
    };
    let store = ctx.cx().store();
    let mut head = binder.ty;
    if let Some(Term::App(fun, _)) = store.term(head) {
        head = fun;
    }
    let Some(Term::Proj(base, _, _)) = store.term(head) else {
        return false;
    };
    let Some(Term::Var(ix)) = store.term(base) else {
        return false;
    };
    at.checked_sub(1)
        .and_then(|last| last.checked_sub(ix.0 as usize))
        .and_then(|place| list.get(place))
        .is_some_and(|named| named.key)
}

/// Whether two types convert as they stand, with nothing solved.
///
/// # Cost
///
/// One [`lus_core::conv::convert`] of the two types, with nothing solved: the
/// cost is conversion's, which reads both as far as they differ.
///
/// # Called by
///
/// `crate::moves::bytes_move`, `crate::facts::reading`,
/// `crate::moves::cell_over_bytes`, `crate::moves::spelling`.
pub(crate) fn converts_as_is<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Elab<'r, bool> {
    let at = lus_core::conv::ConvAt {
        depth: ctx.depth(),
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let (cx, levels) = ctx.core_mut();
    let equal =
        lus_core::conv::convert(cx, levels, at, one, other, &mut lus_core::conv::NoSolving)?;
    Ok(equal.is_equal())
}

/// True when a term is a value form as the core writes it: a literal, a
/// string, a lambda, a constructor or the name of a top-level definition
/// (`lang.md` 2.15). A key is given it as it stands.
fn is_written_value_form<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    matches!(
        ctx.cx().store().term(term),
        Some(
            Term::Integer(..)
                | Term::Nat(_)
                | Term::Str(_)
                | Term::Lam(..)
                | Term::Ctor(..)
                | Term::Global(..)
                | Term::TypeCon(..)
        )
    )
}

/// What the entries of a call give: the entry of each binder, the entries
/// by name of binders that may be left out, and the `_` given to binders
/// that run.
struct Plan {
    /// For each binder, the entry that gives it, when one does.
    given: Vec<Option<Written>>,
    /// The entries by name of binders a call may leave out, in the order they
    /// were written: they are checked first.
    first: Vec<(usize, Written)>,
    /// A `_` given by name to a binder that runs, or to one a call writes
    /// though it does not run, which asks the checker for it; with the binder.
    runtime_holes: Vec<(usize, ExprId)>,
    /// The binders that a call writes though they do not run, and that this
    /// call leaves out.
    missing: Vec<usize>,
}

/// Reads the entries of a call against the roles of the binders, and
/// reports the first one that is not written as the callee asks
/// (`lang.md` 2.3).
/// Notes that the call went by the name `sym` among the parameters of what
/// it calls, when that is a global: where its parameters have that name is
/// what the call depends on, and a hash of the type does not hold it.
fn note_param(ctx: &Ctx<'_, '_>, call: &Call, sym: Symbol) {
    if let Some(global) = call.global {
        let name = ctx.session().interner.shared(sym);
        lus_term::read_set::note(|| lus_term::read_set::Read::Param { global, name });
    }
}

fn read_entries<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &[Binder],
    args: &[Arg],
    origin: Origin,
    what: &str,
    call: &Call,
    leaving_out: bool,
) -> Elab<'r, Plan> {
    let kind = kind_of(list, call);
    let callee = match &call.name {
        Some(name) => format!("`{name}`"),
        None => what.to_string(),
    };
    let mut plan = Plan {
        given: vec![None; list.len()],
        first: Vec::new(),
        runtime_holes: Vec::new(),
        missing: Vec::new(),
    };
    // The entries in the order they were written, each with its binder,
    // whether it went by name, and where it is written.
    let mut order: Vec<(usize, bool, Loc)> = Vec::new();
    let mut next_by_position = 0usize;
    for (place, arg) in args.iter().enumerate() {
        let written = Written {
            expr: arg.value,
            place,
        };
        let is_hole = matches!(ctx.expr(arg.value), Expr::Hole);
        if let Some(name) = arg.name {
            note_param(ctx, call, name.sym);
            let wanted = ctx.name(name.sym);
            let loc = ctx.loc_of_span(name.span);
            let text = ctx.text(name.sym).to_string();
            let Some(at) = list.iter().position(|binder| binder.name == wanted) else {
                return Err(no_binder(ctx, loc, &text, list, &callee));
            };
            let twice = plan.given.get(at).copied().flatten().is_some();
            let role = list.get(at).map_or(Role::Named, |binder| binder.role);
            let pun = matches!(ctx.expr(arg.value), Expr::Name(value) if value.sym == name.sym);
            // Once a binder with a default is not written in its place,
            // every later one is written by name (`lang.md` 2.3). The
            // entries by position all come before one by name.
            let after_default = list
                .get(next_by_position..at)
                .is_some_and(|before| before.iter().any(|binder| binder.role == Role::Defaulted));
            // The one entry of a tuple value gives a field of any role, and
            // the variable of its name is written `(name)` (`lang.md` 2.13):
            // `(name = name)` means the same, a warning whose fix writes the
            // name alone. A tuple the checker wrote says nothing.
            if pun && call.one_entry == OneEntry::Named && !call.made {
                let entry = Span::new(name.span.start, ctx.expr_loc(arg.value).span.end);
                let mut diagnostic = entry_diagnostic(
                    loc,
                    &text,
                    format!("write `({text})`: one bare name is the field of its name"),
                    "write the name",
                );
                if crate::edits::value_is(ctx, arg, &text) {
                    diagnostic = diagnostic.with_edit(ctx.loc_of_span(entry), text.clone());
                }
                ctx.spell(diagnostic);
            }
            match (kind, role) {
                // The one entry of a tuple value names its field on a tuple
                // of class `ghost` too (`lang.md` 2.13).
                (Callee::Erased, Role::Positional) if call.one_entry != OneEntry::No => {}
                // A former that leaves parameters out may write a parameter
                // that is a type by name, and leave the value parameters
                // out: `Guarded(P = Q)` (`lang.md` 2.3).
                (Callee::Erased, Role::Positional) if leaving_out => {}
                (Callee::Erased, Role::Positional) if after_default => {}
                (Callee::Erased, Role::Positional) => {
                    let diagnostic = entry_diagnostic(
                        loc,
                        &text,
                        format!(
                            "{callee} takes its arguments by position: write the value of `{text}` in its place"
                        ),
                        "by position",
                    );
                    let Some(edit) = by_position(ctx, list, args, at) else {
                        return Err(ElabError::of(diagnostic));
                    };
                    // With its fix the entry means what it says: the call is
                    // checked with it in its place.
                    if !call.made {
                        ctx.spell(diagnostic.with_edit(edit.loc, edit.replacement));
                    }
                    if twice {
                        return Err(given_twice(ctx, loc, &text, list));
                    }
                    if let Some(slot) = plan.given.get_mut(at) {
                        *slot = Some(written);
                    }
                    order.push((at, false, loc));
                    continue;
                }
                (_, Role::Named | Role::Written { .. }) | (Callee::Runtime, Role::Positional) => {
                    // `name = name` is checked as the bare `name` it is
                    // written as (`lang.md` 2.3).
                    if pun && call.one_entry == OneEntry::No && !call.made {
                        let entry = Span::new(name.span.start, ctx.expr_loc(arg.value).span.end);
                        let mut diagnostic = entry_diagnostic(
                            loc,
                            &text,
                            format!("write `{text}`: a bare name fills the binder of its name"),
                            "write the name",
                        );
                        if crate::edits::value_is(ctx, arg, &text) {
                            diagnostic = diagnostic.with_edit(ctx.loc_of_span(entry), text.clone());
                        }
                        ctx.spell(diagnostic);
                    }
                    if is_hole {
                        plan.runtime_holes.push((at, arg.value));
                    }
                }
                // `name = _` at a counted callee asks what leaving the entry
                // out asks: it is the error of an entry that leaving out
                // gives as well, and the call is checked with it left out
                // (`lang.md` 2.3). At an erased callee it may stand in a
                // signature, where it is a binder with no name.
                (Callee::Runtime, Role::Implicit | Role::Defaulted | Role::Found) if is_hole => {
                    let entry = crate::edits::entry_span(ctx, arg);
                    let mut diagnostic = Diagnostic::new(
                        codes::ENTRY_THAT_LEAVING_OUT_GIVES,
                        ctx.loc_of_span(entry),
                        format!("`{text} = _` asks what leaving it out asks: leave it out"),
                    )
                    .with_data("binder", Data::str(text.as_str()));
                    if let Some(edit) = crate::edits::without_entry(ctx, args, place) {
                        diagnostic.edits.push(edit);
                    }
                    if !call.made {
                        ctx.spell(diagnostic);
                    }
                    if twice {
                        return Err(given_twice(ctx, loc, &text, list));
                    }
                    order.push((at, true, loc));
                    continue;
                }
                // A token given by name is checked in its place, as a token
                // the checker finds is asked where the call ends: an address
                // the call writes before it is its address, and the token is
                // cast to it along a proof that the two are the same
                // (`lang.md` 3.4 and 4.6).
                (Callee::Runtime, Role::Found) => {}
                _ => plan.first.push((at, written)),
            }
            // How the entry breaks the rule of its binder says more than
            // that it is given twice, so it is told first.
            if twice {
                return Err(given_twice(ctx, loc, &text, list));
            }
            if let Some(slot) = plan.given.get_mut(at) {
                *slot = Some(written);
            }
            order.push((at, true, loc));
            continue;
        }
        let loc = ctx.expr_loc(arg.value);
        match kind {
            Callee::Runtime => {
                if is_hole {
                    return Err(entry_error(
                        loc,
                        "_",
                        format!(
                            "{callee} takes no `_`: leave the entry out, or write its value by name"
                        ),
                        "leave it out",
                    ));
                }
                let found = match pun_of(ctx, arg.value) {
                    Some(sym) => {
                        note_param(ctx, call, sym);
                        let wanted = ctx.name(sym);
                        list.iter()
                            .position(|binder| binder.name == wanted)
                            .map(|at| (at, sym))
                    }
                    None => None,
                };
                match found {
                    Some((at, sym))
                        if list.get(at).is_some_and(|binder| {
                            matches!(binder.role, Role::Named | Role::Written { .. })
                        }) =>
                    {
                        if plan.given.get(at).copied().flatten().is_some() {
                            return Err(given_twice(ctx, loc, ctx.text(sym), list));
                        }
                        if let Some(slot) = plan.given.get_mut(at) {
                            *slot = Some(written);
                        }
                        order.push((at, false, loc));
                    }
                    Some((at, sym)) => {
                        let text = ctx.text(sym).to_string();
                        let role = list.get(at).map(|binder| binder.role);
                        let what = match role {
                            Some(Role::Found) => "a token",
                            _ => "erased",
                        };
                        // The bare name means the variable of its name, which
                        // `name = name` says: the call is checked so.
                        let mut diagnostic = entry_diagnostic(
                            loc,
                            &text,
                            format!(
                                "`{text}` is {what}, and a bare name never fills it: write `{text} = {text}`"
                            ),
                            "by name",
                        );
                        if crate::edits::value_is(ctx, arg, &text) {
                            diagnostic = diagnostic.with_edit(loc, format!("{text} = {text}"));
                        }
                        if !call.made {
                            ctx.spell(diagnostic);
                        }
                        if plan.given.get(at).copied().flatten().is_some() {
                            return Err(given_twice(ctx, loc, &text, list));
                        }
                        if role != Some(Role::Found) {
                            plan.first.push((at, written));
                        }
                        if let Some(slot) = plan.given.get_mut(at) {
                            *slot = Some(written);
                        }
                        order.push((at, true, loc));
                    }
                    None => {
                        let wanted = list
                            .iter()
                            .enumerate()
                            .find(|(at, binder)| {
                                matches!(binder.role, Role::Named | Role::Written { .. })
                                    && plan.given.get(*at).copied().flatten().is_none()
                            })
                            .map(|(_, binder)| ctx.text_of(binder.name));
                        let value = source_of(ctx, arg.value).unwrap_or_else(|| "...".to_string());
                        let hint = match wanted {
                            Some(name) => format!("write `{name} = {value}`"),
                            None => "no binder is left for it".to_string(),
                        };
                        return Err(entry_error(
                            loc,
                            &value,
                            format!("{callee} takes its arguments by name: {hint}"),
                            "by name",
                        ));
                    }
                }
            }
            Callee::Erased => {
                if let Some((before, _, _)) = order.iter().find(|(_, by_name, _)| *by_name) {
                    let name = list
                        .get(*before)
                        .map(|binder| ctx.text_of(binder.name))
                        .unwrap_or_default();
                    return Err(entry_error(
                        loc,
                        &name,
                        format!(
                            "the entries by position come first: write `{name} = ...` after them"
                        ),
                        "order",
                    ));
                }
                let slot = list
                    .iter()
                    .enumerate()
                    .skip(next_by_position)
                    .find(|(at, binder)| {
                        binder.role != Role::Implicit
                            && plan.given.get(*at).copied().flatten().is_none()
                    })
                    .map(|(at, _)| at);
                let Some(at) = slot else {
                    let found = args.iter().filter(|arg| arg.name.is_none()).count();
                    let whole = ctx.loc(origin);
                    let error = wrong_count(ctx, whole, list, found, what, "argument");
                    // An entry by position past the positional binders, where
                    // a binder with a default is left, is that binder's: the
                    // fix writes it by name, and the call is checked so.
                    let Some(at) = list.iter().enumerate().position(|(other, binder)| {
                        other >= next_by_position
                            && binder.role == Role::Implicit
                            && plan.given.get(other).copied().flatten().is_none()
                    }) else {
                        return Err(error);
                    };
                    let name = list
                        .get(at)
                        .map(|binder| ctx.text_of(binder.name))
                        .unwrap_or_default();
                    let ElabError::Plain(mut diagnostic) = error else {
                        return Err(error);
                    };
                    if let Some(value) = crate::edits::value_text(ctx, arg) {
                        diagnostic.edits.push(lus_diag::diagnostic::Edit {
                            loc,
                            replacement: format!("{name} = {value}"),
                        });
                        diagnostic.loc = loc;
                    }
                    if !call.made {
                        ctx.spell(*diagnostic);
                    }
                    next_by_position = at.saturating_add(1);
                    plan.first.push((at, written));
                    if let Some(slot) = plan.given.get_mut(at) {
                        *slot = Some(written);
                    }
                    order.push((at, false, loc));
                    continue;
                };
                next_by_position = at.saturating_add(1);
                if let Some(slot) = plan.given.get_mut(at) {
                    *slot = Some(written);
                }
                order.push((at, false, loc));
            }
        }
    }
    // Entries out of order mean what they say, run in the order written: the
    // call is checked, and the warning's fix writes them in the order of the
    // declaration. With no fix that keeps what runs first, nothing is said.
    if let Err(diagnostic) = check_order(ctx, list, &order, kind)
        && !call.made
        && let Some(edit) = in_order(ctx, list, args, &order, kind)
    {
        ctx.spell(diagnostic.with_edit(edit.loc, edit.replacement));
    }
    // What a call has to write and did not.
    for (at, binder) in list.iter().enumerate() {
        if plan.given.get(at).copied().flatten().is_some() {
            continue;
        }
        match binder.role {
            // A former of a key, `A.State(instance)`, is a token or a value by
            // the key the call fixes: asked of the tokens in scope where the
            // call ends, and written where it is a value (`lang.md` 2.3).
            Role::Named if kind == Callee::Runtime && former_of_a_key(ctx, list, at) => {}
            Role::Named => {
                let name = ctx.text_of(binder.name);
                let loc = ctx.loc(origin);
                let mut diagnostic =
                    entry_diagnostic(loc, &name, format!("missing `{name} = ...`"), "missing");
                diagnostic.code = codes::ENTRY_MISSING_OR_TWICE;
                return Err(ElabError::of(diagnostic));
            }
            // A binder a call writes that does not run is asked of the
            // checker once its type is known, and the call is the error
            // that says so (`lang.md` 2.3).
            Role::Written { .. } => plan.missing.push(at),
            // The other fields of a tuple value of one entry are found
            // (`lang.md` 2.13).
            Role::Positional if call.one_entry != OneEntry::No => {}
            // A former that leaves parameters out leaves out each one no
            // entry gives (`lang.md` 2.3).
            Role::Positional if leaving_out => {}
            Role::Positional => {
                let found = args.iter().filter(|arg| arg.name.is_none()).count();
                let loc = ctx.loc(origin);
                return Err(wrong_count(ctx, loc, list, found, what, "argument"));
            }
            // A token left out is asked of the tokens in scope where the
            // call ends (`lang.md` 2.3 and 4.6).
            Role::Found | Role::Implicit | Role::Defaulted => {}
        }
    }
    Ok(plan)
}

/// The edit that writes the entries of a call in the order `check_order`
/// asks: the named or positional ones first, then the ones a call may leave
/// out, each group in the order of the declaration. `order` holds, for each
/// entry as written, its binder and whether it is written by name.
fn in_order<'r>(
    ctx: &Ctx<'_, 'r>,
    list: &[Binder],
    args: &[Arg],
    order: &[(usize, bool, Loc)],
    kind: Callee,
) -> Option<lus_diag::diagnostic::Edit> {
    if order.len() != args.len() {
        return None;
    }
    let mut keyed: Vec<((bool, usize), usize, String)> = Vec::with_capacity(args.len());
    for (written, ((at, by_name, _), arg)) in order.iter().zip(args).enumerate() {
        let binder = list.get(*at)?;
        let left_out = *by_name
            && match kind {
                Callee::Runtime => !matches!(binder.role, Role::Named | Role::Written { .. }),
                Callee::Erased => matches!(binder.role, Role::Implicit | Role::Defaulted),
            };
        keyed.push((
            (left_out, *at),
            written,
            crate::edits::entry_text(ctx, arg)?,
        ));
    }
    keyed.sort_by_key(|(key, _, _)| *key);
    // The entries run in the order written (`lang.md` 2.3): an edit that
    // puts one call before another it came after would change what runs
    // first, so there is none.
    let calls: Vec<usize> = keyed
        .iter()
        .map(|(_, written, _)| *written)
        .filter(|written| {
            args.get(*written)
                .is_some_and(|arg| holds_a_call(ctx, arg.value))
        })
        .collect();
    if calls.windows(2).any(|pair| pair[0] > pair[1]) {
        return None;
    }
    let texts: Vec<String> = keyed.into_iter().map(|(_, _, text)| text).collect();
    crate::edits::entries_again(ctx, args, &texts)
}

/// Whether the expression an entry writes holds a call or an `await`
/// anywhere: what may run with an effect.
fn holds_a_call<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return true;
    };
    let mut work = vec![lus_syntax::ast::NodeId::Expr(expr)];
    while let Some(node) = work.pop() {
        if let lus_syntax::ast::NodeId::Expr(at) = node
            && matches!(ast.expr(at), Expr::Call { .. } | Expr::Await(_))
        {
            return true;
        }
        ast.children_into(node, &mut work);
    }
    false
}

/// The edit that writes the entries of a call to an erased callee with the
/// binder at `made` given by position: the entries without a name, and the
/// one of that binder by its value, in the order of their binders, then the
/// entries by name in the order of theirs. None where an entry names no
/// binder, or the entries without a name are not as many as the binders
/// before the next one with a default.
fn by_position<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &[Binder],
    args: &[Arg],
    made: usize,
) -> Option<lus_diag::diagnostic::Edit> {
    let mut slots = list
        .iter()
        .enumerate()
        .filter(|(at, binder)| *at == made || binder.role == Role::Positional)
        .map(|(at, _)| at);
    let mut first: Vec<(usize, String)> = Vec::new();
    let mut after: Vec<(usize, String)> = Vec::new();
    for arg in args {
        match arg.name {
            Some(name) => {
                let wanted = ctx.name(name.sym);
                let at = list.iter().position(|binder| binder.name == wanted)?;
                match at == made || list.get(at)?.role == Role::Positional {
                    true => first.push((at, crate::edits::value_text(ctx, arg)?)),
                    false => after.push((at, crate::edits::entry_text(ctx, arg)?)),
                }
            }
            None => {
                let at =
                    slots.find(|at| *at != made && !first.iter().any(|(taken, _)| taken == at))?;
                first.push((at, crate::edits::value_text(ctx, arg)?));
            }
        }
    }
    first.sort_by_key(|(at, _)| *at);
    after.sort_by_key(|(at, _)| *at);
    let texts: Vec<String> = first
        .into_iter()
        .chain(after)
        .map(|(_, text)| text)
        .collect();
    crate::edits::entries_again(ctx, args, &texts)
}

/// The order of the entries (`lang.md` 2.3): the named or positional ones
/// first, in the order of the declaration, then the ones a call may leave
/// out, in the order of the declaration too.
fn check_order<'r>(
    ctx: &Ctx<'_, 'r>,
    list: &[Binder],
    order: &[(usize, bool, Loc)],
    kind: Callee,
) -> Result<(), Diagnostic> {
    let may_leave_out = |at: usize| {
        list.get(at).is_some_and(|binder| match kind {
            Callee::Runtime => !matches!(binder.role, Role::Named | Role::Written { .. }),
            Callee::Erased => matches!(binder.role, Role::Implicit | Role::Defaulted),
        })
    };
    let name_of = |at: usize| {
        list.get(at)
            .map(|binder| ctx.text_of(binder.name))
            .unwrap_or_default()
    };
    // The last binder of each of the two groups, the entries a call has to
    // write and the ones it may leave out.
    let mut last: [Option<usize>; 2] = [None, None];
    let mut first_left_out: Option<usize> = None;
    for (at, by_name, loc) in order {
        let name = name_of(*at);
        // An entry by position of an erased callee is read in order, so only
        // an entry by name can stand before one that comes first.
        let left_out = *by_name && may_leave_out(*at);
        match (left_out, first_left_out) {
            (false, Some(erased)) => {
                let what = match list.get(erased).map(|binder| binder.role) {
                    Some(Role::Found) => "a token",
                    _ => "erased",
                };
                let erased = name_of(erased);
                return Err(entry_diagnostic(
                    *loc,
                    &erased,
                    format!("`{erased}` is {what}; write it after `{name}`"),
                    "order",
                ));
            }
            (true, None) => first_left_out = Some(*at),
            _ => {}
        }
        let group = usize::from(left_out);
        if let Some(before) = last.get(group).copied().flatten()
            && *at < before
        {
            let later = name_of(before);
            return Err(entry_diagnostic(
                *loc,
                &name,
                format!("`{name}` comes before `{later}`"),
                "order",
            ));
        }
        if let Some(slot) = last.get_mut(group) {
            *slot = Some(*at);
        }
    }
    Ok(())
}

/// The name an entry with no name fills: `x` is the pun on the binder
/// named `x` (`lang.md` 2.3).
fn pun_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<Symbol> {
    match ctx.expr(expr) {
        Expr::Name(name) => Some(name.sym),
        _ => None,
    }
}

/// The text of an expression as the source wrote it, for a message that
/// says how to write it again.
fn source_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<String> {
    let loc = ctx.expr_loc(expr);
    let text = ctx.session().sources.text(loc.file);
    let found = text.get(loc.span.start as usize..loc.span.end as usize)?;
    Some(found.to_string())
}

/// What "cannot infer" says of a binder a call left out: its name, and what
/// to write. A fuel asked of the checker inside its own definition is a
/// piece of the fuel there (`lang.md` 2.3).
fn left_out_slot<'r>(
    ctx: &Ctx<'_, 'r>,
    binder: &Binder,
    ty: &Value<'r>,
    inside: bool,
) -> Elab<'r, LeftOut> {
    let name = ctx.text_of(binder.name);
    let acc = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeAccessible);
    let fuel = inside
        && binder.default.given().is_some()
        && matches!(ctx.force(ty)?, Value::TypeCon(found, ..) if Some(found) == acc);
    let write = match fuel {
        true => format!("{name} = {name}.below(p)"),
        false => format!("{name} = ..."),
    };
    Ok(LeftOut { name, write })
}

/// The binders a call left out whose type is a trait of operations at a
/// number of the language, each given that number's instance by the table
/// (`lang.md` 4.7). A binder that unification or a token already fixed keeps
/// what it has. A binder whose number is still an unknown is given back,
/// and with `defers` it waits for the number to the end of the definition
/// ([`crate::table::settle`]): the rest of the definition may fix it.
///
/// # Cost
///
/// For each binder left out and still open, its type and one
/// [`crate::table::fill`].
fn fill_from_table<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    left_out: &[bool],
    origin: Origin,
    defers: bool,
) -> Elab<'r, Vec<usize>> {
    let mut waits = Vec::new();
    for (at, binder) in list.iter().enumerate() {
        if left_out.get(at) != Some(&true) {
            continue;
        }
        let Some(meta) = metas.get(at) else {
            continue;
        };
        if !matches!(ctx.force(meta)?, Value::Flex(..)) {
            continue;
        }
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        match crate::table::fill(ctx, &ty)? {
            crate::table::Fill::Instance(term) => {
                let value = ctx.eval(term)?;
                ctx.unify(origin, &value, meta)?;
            }
            crate::table::Fill::Waits => {
                waits.push(at);
                if defers {
                    ctx.defer_instance(crate::table::DeferredInstance {
                        scope: ctx.scope(),
                        ty,
                        meta: *meta,
                        origin,
                    });
                }
            }
            crate::table::Fill::Nothing => {}
        }
    }
    Ok(waits)
}

/// The default of a binder the call left out, under the arguments before
/// it, checked against its binder's type at this call (`lang.md` 2.3). One
/// that does not fit is LUS2022, which names the binder and the value.
fn default_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    at: usize,
    default: TermId,
    origin: Origin,
) -> Elab<'r, Value<'r>> {
    let env = binders.under(ctx, metas.get(..at).unwrap_or_default())?;
    let value = ctx.eval_in(&env, default)?;
    let Some(binder) = list.get(at).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let wanted = binder_type(ctx, binders, metas, at, binder)?;
    let Some(found) = type_of_default(ctx, binders, list, metas, at, default)? else {
        return Ok(value);
    };
    match ctx.fit(origin, &found, &wanted) {
        Ok(()) => Ok(value),
        Err(ElabError::Mismatch(_)) => {
            let names = ctx.names();
            let shown = ctx.show(&value, &names);
            let wanted = ctx.show(&wanted, &names);
            let found = ctx.show(&found, &names);
            let name = ctx.text_of(binder.name);
            let loc = ctx.loc(origin);
            Err(ElabError::of(
                Diagnostic::new(
                    codes::DEFAULT_THE_CALL_CANNOT_LEAVE_OUT,
                    loc,
                    format!(
                        "the default of `{name}`, `{shown}`, does not fit here: `{name}` is a `{wanted}` and the default a `{found}`; write `{name} = ...`"
                    ),
                )
                .with_data("binder", Data::str(name))
                .with_data("value", Data::str(shown))
                .with_data("expected", Data::str(wanted))
                .with_data("found", Data::str(found)),
            ))
        }
        Err(other) => Err(other),
    }
}

/// The type of a default under the arguments before its binder. A default
/// was elaborated at the declaration with its type inferred there, and that
/// type may mention the binders before it, which the call now gives. The
/// default of a telescope that stands on nothing is typed under those
/// binders; one that stands on the scope, a local function type's, is typed
/// at its value in the scope of the call (`lang.md` 2.3).
fn type_of_default<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    at: usize,
    default: TermId,
) -> Elab<'r, Option<Value<'r>>> {
    if !binders.env.is_empty() {
        let env = binders.under(ctx, metas.get(..at).unwrap_or_default())?;
        let value = ctx.eval_in(&env, default)?;
        let Ok(term) = ctx.quote(&value) else {
            return Ok(None);
        };
        let depth = ctx.depth();
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let Ok(term) = zonk(cx, depth, term) else {
            return Ok(None);
        };
        return Ok(type_of(cx, levels, &mut locals, term).ok());
    }
    let mut locals = Locals::new(ctx.cx().region());
    for (before, binder) in list.iter().enumerate().take(at) {
        let ty = binder_type(ctx, binders, metas, before, *binder)?;
        let Some(value) = metas.get(before) else {
            return Ok(None);
        };
        locals.push_defined(ty, *value);
    }
    let depth = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
    let (cx, levels) = ctx.core_mut();
    let Ok(term) = zonk(cx, depth, default) else {
        return Ok(None);
    };
    Ok(type_of(cx, levels, &mut locals, term).ok())
}

/// LUS2021: a `_` given to a binder that runs, with the value unification
/// gave it (`lang.md` 2.3): a value that runs is always written.
fn runtime_hole<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    at: usize,
    hole: ExprId,
) -> ElabError<'r> {
    let names = ctx.names();
    let name = list
        .get(at)
        .map(|binder| ctx.text_of(binder.name))
        .unwrap_or_default();
    let shown = match metas.get(at).map(|value| ctx.force(value)) {
        Some(Ok(Value::Flex(..))) | Some(Err(_)) | None => None,
        Some(Ok(value)) => Some(ctx.show(&value, &names)),
    };
    let loc = ctx.expr_loc(hole);
    let message = match &shown {
        Some(value) => {
            format!("`{name}` runs, and a value that runs is written: write `{value}` here")
        }
        None => format!("`{name}` runs, and a value that runs is written: write it here"),
    };
    let mut diagnostic = Diagnostic::new(codes::HOLE_IN_A_RUNTIME_POSITION, loc, message)
        .with_data("binder", Data::str(name));
    if let Some(value) = shown {
        diagnostic = diagnostic.with_data("value", Data::str(value));
    }
    ElabError::of(diagnostic)
}

/// LUS2020: an entry that is not written as the callee asks, with the rule
/// it broke (`lang.md` 2.3).
///
/// # Cost
///
/// Constant time: one diagnostic.
///
/// # Called by
///
/// `crate::names::module_entry`, `crate::matching::write_the_name`,
/// `crate::matching::write_it_out`, [`bare_constructor`].
pub(crate) fn entry_error<'r>(loc: Loc, entry: &str, message: String, rule: &str) -> ElabError<'r> {
    ElabError::of(entry_diagnostic(loc, entry, message, rule))
}

/// The diagnostic of [`entry_error`], for one that is noted as a spelling
/// and leaves the definition checked.
pub(crate) fn entry_diagnostic(loc: Loc, entry: &str, message: String, rule: &str) -> Diagnostic {
    Diagnostic::new(codes::ENTRY_NOT_WRITTEN_AS_ASKED, loc, message)
        .with_data("entry", Data::str(entry))
        .with_data("rule", Data::str(rule))
}

/// LUS2009: a name that is no binder of what is called, with its binders.
///
/// # Cost
///
/// Reads the name of every binder as text, linear in their number.
///
/// # Called by
///
/// [`read_entries`].
pub(crate) fn no_binder<'r>(
    ctx: &Ctx<'_, 'r>,
    at: Loc,
    name: &str,
    list: &[Binder],
    callee: &str,
) -> ElabError<'r> {
    let binders: Vec<Data> = list
        .iter()
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            at,
            format!("`{name}` is not a binder of {callee}"),
        )
        .with_data("name", Data::str(name))
        .with_data("binders", Data::List(binders)),
    )
}

/// Notes every argument given to a binder of type `c Type` with a class, to
/// be checked by class once the holes of the definition are decided
/// (`lang.md` 1.3): until then the argument may be an unknown.
fn note_class_checks<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    list: &[Binder],
    metas: &[Value<'r>],
    terms: &[Option<TermId>],
    given_at: &[Option<ExprId>],
    origin: Origin,
) -> Elab<'r, ()> {
    for (at, binder) in list.iter().enumerate() {
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        // `linear` on a type whose class is not known is read at each instance:
        // there the type has to be in the program, as a type given to a
        // binder of `linear Type` has (`lang.md` 1.2).
        if binder.written == lus_term::term::Written::Once
            && !matches!(
                crate::roles::class_here(ctx, &ty)?,
                lus_core::class::Class4::One | lus_core::class::Class4::Many
            )
        {
            let loc = match given_at.get(at).copied().flatten() {
                Some(expr) => ctx.expr_loc(expr),
                None => ctx.loc(origin),
            };
            let class = crate::roles::class_here(ctx, &ty)?;
            if matches!(
                class,
                lus_core::class::Class4::Zero | lus_core::class::Class4::Tracked
            ) {
                // Known here already: the error stands before what the
                // rest of the body would report about the value.
                let names = ctx.names();
                let text = ctx.show(&ty, &names);
                let found = crate::roles::class_text(class);
                let binder = ctx.text_of(binder.name);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::CLASS_ARGUMENT_DOES_NOT_FIT,
                        loc,
                        crate::top::marked_misfit(&binder, &text, found),
                    )
                    .with_data("argument", Data::str(text))
                    .with_data("class", Data::str(found))
                    .with_data("wanted", Data::str("1")),
                ));
            }
            let arg = ctx.quote(&ty)?;
            let types = scope_types(ctx);
            let names = ctx.names().to_vec();
            let marked = Some(ctx.text_of(binder.name));
            ctx.note_class_check(ClassCheck {
                loc,
                arg,
                sort: lus_term::term::SortClass::One,
                types,
                names,
                marked,
            });
            continue;
        }
        let Value::Sort(_, sort) = ctx.force(&ty)? else {
            continue;
        };
        if sort == lus_term::term::SortClass::Any {
            continue;
        }
        let Some(arg) = terms.get(at).copied().flatten() else {
            continue;
        };
        let loc = match given_at.get(at).copied().flatten() {
            Some(expr) => ctx.expr_loc(expr),
            None => ctx.loc(origin),
        };
        let types = scope_types(ctx);
        let names = ctx.names().to_vec();
        ctx.note_class_check(ClassCheck {
            loc,
            arg,
            sort,
            types,
            names,
            marked: None,
        });
    }
    Ok(())
}

/// The element type and the length of `Array(T, n)`: the prelude's former is
/// the checker's own term (`lang.md` 2.10). The head
/// is read through what it stands for, so `Array = prelude.Array;` is `Array`.
fn array_parts<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fun: TermId,
    matched: &Matched<'r>,
) -> Option<(TermId, TermId)> {
    let [elem, len] = matched.terms.as_slice() else {
        return None;
    };
    let array = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeArray)?;
    // A global whose body is a function is no name of the former, and the
    // call reads no more of that body than this: a call of a lemma does not
    // rest on its proof.
    if let Some(Term::Global(id, ..)) = ctx.cx().store().term(fun)
        && ctx.cx().signature().body_is_function(ctx.cx().store(), id) == Some(true)
    {
        return None;
    }
    let head = ctx.eval(fun).and_then(|head| ctx.force(&head)).ok()?;
    match head {
        Value::Rigid(Head::Global(id, ..), ref spine) if id == array && spine.is_empty() => {
            Some((*elem, *len))
        }
        _ => None,
    }
}

/// The types of the variables in scope, by level, as the class of a type
/// reads them.
fn scope_types<'r>(ctx: &Ctx<'_, 'r>) -> Vec<Value<'r>> {
    ctx.locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| local.ty)
        .collect()
}

/// One argument as the source wrote it: what it is, and where it stands among
/// the arguments of the call.
#[derive(Clone, Copy)]
struct Written {
    /// The expression.
    expr: ExprId,
    /// Its place in the arguments, counting from the first one.
    place: usize,
}

/// Whether an argument waits for the others: it takes its
/// type from where it stands, and the type of its binder is not known yet.
///
/// The order in which a writer gives the arguments by name must not decide
/// whether a call checks (`lang.md` 2.3), so `f(item: uninit, T: CellState(T))`
/// and `f(T: CellState(T), item: uninit)` are one program.
fn waits<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    metas: &[Value<'r>],
    at: usize,
    arg: ExprId,
    binder: Binder,
) -> Elab<'r, bool> {
    // An operation of the prelude named unapplied is the number's own
    // definition once the number is known (`lang.md` 2.12): it waits while
    // the type of the first binder of its function type is still open.
    if crate::numbers::is_operation(ctx, arg) {
        let ty = binder_type(ctx, binders, metas, at, binder)?;
        let Value::Pi(closure, _) = ctx.force(&ty)? else {
            return Ok(false);
        };
        let Some(first) = ctx
            .cx()
            .store()
            .telescope(closure.telescope)
            .and_then(|list| list.first().copied())
        else {
            return Ok(false);
        };
        let first = ctx.eval_in(&closure.env, first.ty)?;
        return Ok(matches!(ctx.force(&first)?, Value::Flex(..)));
    }
    if !takes_its_type(ctx, arg) {
        return Ok(false);
    }
    let ty = binder_type(ctx, binders, metas, at, binder)?;
    Ok(matches!(ctx.force(&ty)?, Value::Flex(..)))
}

/// Whether an argument waits for the tokens of its call: a lambda for a
/// tracked function type whose type still holds an unknown. The tokens of
/// such a lambda are its binders, so its body finds nothing in a binder
/// whose type is not known, and a token that the call finds may be what
/// fixes it (`lang.md` 2.3).
fn waits_for_tokens<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    metas: &[Value<'r>],
    at: usize,
    arg: ExprId,
    binder: Binder,
) -> Elab<'r, bool> {
    if !matches!(ctx.expr(arg), Expr::Lambda { .. }) {
        return Ok(false);
    }
    let ty = binder_type(ctx, binders, metas, at, binder)?;
    let ty = ctx.force(&ty)?;
    if !matches!(ty, Value::Pi(_, PiClass::Tracked)) {
        return Ok(false);
    }
    let depth = ctx.depth();
    let (cx, _) = ctx.core_mut();
    Ok(!crate::unify::mentioned_metas(cx, depth, &ty)?.is_empty())
}

/// Whether an expression has no type of its own, so that it can only be
/// checked once the type of its place is known (`lang.md` 2.3).
///
/// A bare name is one of these when some type in scope has a constructor of
/// that name, whether or not the name also reaches a local or an item: rule 1
/// gives the constructor when the type is known and the local or the
/// global when it is not, so a call that read the name before it knew the
/// type would let the order of the arguments decide which of the two the
/// writer gets, and say nothing (`lang.md` 2.3, and `half` of 2.3 is the
/// name that has both readings).
fn takes_its_type<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Lambda { .. }
        | Expr::Tuple(_)
        | Expr::Ctor(_)
        | Expr::Match { .. }
        | Expr::Loop(_) => true,
        Expr::Call { head, .. } => matches!(ctx.expr(head), Expr::Ctor(_)),
        Expr::Name(name) => ctx
            .types_with_ctor(name.sym)
            .iter()
            .any(|(type_con, ctor)| ctx.ctor_is_visible(*type_con, *ctor)),
        _ => false,
    }
}

/// The type of one binder, under the values of the binders before it.
fn binder_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    metas: &[Value<'r>],
    at: usize,
    binder: Binder,
) -> Elab<'r, Value<'r>> {
    let env = binders.under(ctx, metas.get(..at).unwrap_or_default())?;
    ctx.eval_in(&env, binder.ty)
}

/// One argument, as [`given`] checks it. A token written by name for a
/// binder that is found went to this callee, which LUS4018 says of it later
/// (`lang.md` 4.6).
#[allow(clippy::too_many_arguments)]
fn given_by<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    metas: &[Value<'r>],
    at: usize,
    arg: ExprId,
    terms: &mut [Option<TermId>],
    binder: Binder,
    call: &Call,
) -> Elab<'r, ()> {
    let used = ctx.token_uses_len();
    given(ctx, binders, metas, at, arg, terms, binder, call)?;
    if binder.role == Role::Found
        && let Some(name) = &call.name
    {
        let by = crate::ctx::By {
            text: name.clone(),
            back: call
                .global
                .is_some_and(|global| crate::memory::gives_back_global(ctx, global)),
        };
        ctx.token_uses_went_to(used, &by);
    }
    Ok(())
}

/// One argument, by name or by position: it is checked against the type of
/// its binder, under the values of the binders before it, and made equal to
/// the metavariable that stood for it.
///
/// What stood for it is read by the types of the binders after it, and of
/// the result, which name an array written out as the list of its full
/// cells: `[a, b]` is `contents([a, b])` there (`lang.md` 2.10). The term
/// keeps the array as it is written. An array whose cast is put off
/// (`lang.md` 3.4) is named so once the cast is in.
#[allow(clippy::too_many_arguments)]
fn given<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    metas: &[Value<'r>],
    at: usize,
    arg: ExprId,
    terms: &mut [Option<TermId>],
    binder: Binder,
    call: &Call,
) -> Elab<'r, ()> {
    let ty = binder_type(ctx, binders, metas, at, binder)?;
    let was = position_of(ctx, binder, &ty, call)?;
    let term = argument(ctx, arg, &ty, binder, was)?;
    let value = ctx.eval(term)?;
    ctx.set_position(was);
    if let Some(slot) = terms.get_mut(at) {
        *slot = Some(term);
    }
    let Some(meta) = metas.get(at) else {
        return Ok(());
    };
    let origin = ctx.origin_of_expr(arg);
    if matches!(ctx.force(&ty)?, Value::Array(_)) {
        let named = crate::ctx::NamedBy {
            meta: *meta,
            ty,
            origin,
        };
        if ctx.name_by_cast(&value, named)? {
            return Ok(());
        }
    }
    // The elaborator never solves a meta itself: the argument and what
    // stood for it are one equation like any other, and the ones that wait
    // are tried again after it.
    let named = crate::content::as_named(ctx, &ty, value)?;
    ctx.unify(origin, &named, meta)
}

/// One argument checked against the type of its binder, in the position
/// [`position_of`] set. `around` is the position of the call. The argument
/// of a key at a call that runs is computed by the checker as a `constant` is:
/// it is elaborated as the term the checker runs, and an operator in it is
/// bound inside it (`lang.md` 2.12, 2.15).
fn argument<'r>(
    ctx: &mut Ctx<'_, 'r>,
    arg: ExprId,
    ty: &Value<'r>,
    binder: Binder,
    around: Position,
) -> Elab<'r, TermId> {
    if !binder.key || around != Position::Runtime {
        return check(ctx, arg, ty);
    }
    let was = ctx.set_position(Position::Runtime);
    let made = crate::hoist::point(ctx, &[arg], None, Some(ty), &mut |ctx| check(ctx, arg, ty));
    ctx.set_position(was);
    made
}

/// An erased binder takes its argument in an erased position (`lang.md` 2.3):
/// one written `ghost`, a key, and one whose type is of class `ghost` (`lang.md`
/// 1.1). The caller puts back what this gives.
///
/// A field of a constructor of a `ghost type` is the exception. Such a value is
/// built where the program runs only for a binder that holds it `tracked`,
/// and there a field with no mark whose type is a `ghost type` that may hold
/// tokens is held `tracked` in its turn: its argument is counted
/// (`lang.md` 2.4).
fn position_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binder: Binder,
    ty: &Value<'r>,
    call: &Call,
) -> Elab<'r, Position> {
    // A binder written `tracked` holds a token, and its argument is counted.
    // The mark is read at each instance: where the type is of class `ghost`
    // here the binder holds a fact, as one with nothing written does
    // (`lang.md` 1.2).
    let tracked = binder.written == lus_term::term::Written::Tracked;
    let fact = match tracked {
        true => !crate::roles::held_once(ctx, ty)?,
        false => crate::roles::class_here(ctx, ty)? == lus_core::class::Class4::Zero,
    };
    let held_in_turn = fact
        && call.constructor
        && call.callee == Some(Callee::Erased)
        && binder.written == lus_term::term::Written::None
        && ctx.position() == Position::Runtime
        && crate::roles::held_once(ctx, ty)?;
    let erased =
        binder.written == lus_term::term::Written::Ghost || binder.key || (fact && !held_in_turn);
    Ok(if binder.key && ctx.position() == Position::Runtime {
        ctx.set_erased(ErasedAs::Key)
    } else if erased {
        ctx.set_erased(ErasedAs::Argument)
    } else {
        ctx.position()
    })
}

/// True when the term being elaborated is the argument of a key.
fn position_is_key<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.position() == Position::Erased && ctx.erased_as() == ErasedAs::Key
}

/// LUS2010: what is called is no function.
fn not_a_function<'r>(ctx: &mut Ctx<'_, 'r>, callee: ExprId, ty: &Value<'r>) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.expr_loc(callee);
    ElabError::of(
        Diagnostic::new(
            codes::NOT_A_FUNCTION,
            loc,
            format!("this is not a function: its type is `{text}`"),
        )
        .with_data("type", Data::str(text)),
    )
}

/// LUS2055: one binder given twice: an entry is written once
/// (`lang.md` 2.3 and section 8).
///
/// # Cost
///
/// Reads the name of every implicit binder as text, linear in their number.
///
/// # Called by
///
/// `crate::matching::match_fields`, `crate::lambda::check_lambda`,
/// [`read_entries`].
pub(crate) fn given_twice<'r>(
    ctx: &Ctx<'_, 'r>,
    at: Loc,
    name: &str,
    list: &[Binder],
) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_MISSING_OR_TWICE,
            at,
            format!("`{name}` is given twice: write it once"),
        )
        .with_data("entry", Data::str(name))
        .with_data("rule", Data::str("once"))
        .with_data("implicit", Data::List(implicit_names(ctx, list))),
    )
}

/// The names of the implicit binders of a telescope, in order.
fn implicit_names<'r>(ctx: &Ctx<'_, 'r>, list: &[Binder]) -> Vec<Data> {
    list.iter()
        .filter(|binder| binder.is_implicit())
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect()
}

/// LUS2008: too few or too many of what comes by position. `places` is what one
/// of them is called where this is raised: an argument of a call, a parameter
/// of a lambda, a field of a tuple.
///
/// # Cost
///
/// Reads the name of every explicit binder as text, linear in their number.
///
/// # Called by
///
/// `crate::matching::match_fields`, `crate::lambda::check_lambda`,
/// [`read_entries`].
pub(crate) fn wrong_count<'r>(
    ctx: &Ctx<'_, 'r>,
    at: Loc,
    list: &[Binder],
    found: usize,
    what: &str,
    places: &str,
) -> ElabError<'r> {
    let explicit: Vec<Data> = list
        .iter()
        .filter(|binder| !binder.is_implicit())
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = crate::error::counted(explicit.len(), places);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            at,
            format!("{what} takes {wanted} and got {found}"),
        )
        .with_data("parameters", Data::List(explicit))
        .with_data("found", Data::str(found.to_string())),
    )
}

/// LUS2029: a call of `memory.static` that is not the value of a definition
/// at the top level. The checker runs the call, and there it makes no cell
/// (`lang.md` 2.2 and 2.15).
fn static_is_stuck<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, callee: ExprId) -> ElabError<'r> {
    let head = callee_name(ctx, callee).unwrap_or_else(|| "static".to_string());
    let what =
        "which makes a cell of static memory only as the value of a definition at the top level";
    ElabError::of(
        Diagnostic::new(
            codes::CONST_IS_STUCK,
            ctx.expr_loc(expr),
            format!("this call is stuck at `{head}`, {what}"),
        )
        .with_data("head", Data::str(head))
        .with_data("what", Data::str(what)),
    )
}
