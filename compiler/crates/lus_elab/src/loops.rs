//! `loop`, and the fuel the checker makes for a recursion (`lang.md` 2.14
//! and 2.8).
//!
//! A `loop` is a function with a self name, called where it is written, so it
//! elaborates to `App(Fix, firsts)`. When the structural check refuses a
//! `loop` that is not `unbounded`, or a `function` that calls itself, the
//! definition is elaborated again and the checker makes the fuel: that
//! function gets one more binder, whose type is an `Acc` of a measure the
//! search of `measure_search.rs` finds; the body is opened with
//! `Acc(below) = fuel;`, which is a `Match` on the fuel, and every call of the
//! name passes `below(y, p)`. That is the whole translation at the end of
//! `lang.md` 2.14, and a `function` is the same one with the declared
//! function around the call of an inner `Fix` that takes the fuel, so that a
//! caller sees the declared parameters only.
//!
//! **What stands where.** The binder types, the result and the measure are
//! elaborated in the scope the source wrote them in, and the `Fix` may stand
//! deeper than that scope: for a `function` it stands under the declared
//! binders of the `Lam`. So every one of those terms is read again in the
//! environment of the `Fix`'s own binders and written out there, which is
//! what [`open_binders`] does.

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, LevelId, Lvl, Mark, Name, Origin, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, PiClass, SortClass, Term, Unfold,
    Written,
};
use lus_core::value::{Env, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Expr, ExprId, FunctionId};
use lus_syntax::ast::{LoopData, LoopId, LoopState, Range};
use lus_syntax::intern::Symbol;

use crate::call::{self, Binders, Call, Matched};
use crate::ctx::{Ctx, LocalKind, Position, SelfLoopData};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer, value_of_bare_name};
use crate::function;
use crate::holes::AskedBy;
use crate::measure::{self, Built};
use crate::measure_search::{self, Head};
use crate::roles::Callee;
use lus_core::class::Class4;
use lus_core::term::Role;
use lus_syntax::ast::Mark as AstMark;

/// One binder of the function a `loop` or a fuelled `function` stands for:
/// how it is written, and its type under the binders before it.
struct Declared {
    /// Its name as the source wrote it, for a name in the body to find.
    sym: Option<Symbol>,
    /// The binder as it was declared, its type and its default under the
    /// binders before it. Loop state carries no mark, so it is `0` until the
    /// usage pass infers it (`lang.md` 1.2).
    binder: Binder,
}

/// Everything the `Fix` of a `loop` or of a fuelled `function` is built from,
/// as the scope that wrote it left it.
struct Plan {
    /// Where the whole form is written.
    origin: Origin,
    /// The same, as a place in the source.
    loc: Loc,
    /// The name the body calls itself by, for printing.
    name: Name,
    /// That name as the source wrote it, when there is one.
    sym: Option<Symbol>,
    /// Which statement made it (`lang.md` 2.8 and 2.14).
    kind: FixKind,
    /// The binders, with their types under the ones before them.
    declared: Vec<Declared>,
    /// The result type, under those binders.
    result: TermId,
    /// What the measure asks for, or `None` when the recursion owes no fuel:
    /// an `unbounded` loop, or one the structural check accepts.
    fuel: Option<Built>,
    /// The search for the measure of the fuel.
    search: Option<u32>,
    /// Whether the loop says `unbounded`, which the core takes on trust and
    /// never unfolds (`lang.md` 2.14).
    unbounded: bool,
    /// The body.
    body: ExprId,
}

/// A `loop` whose type nothing says.
pub fn infer_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId) -> Elab<(TermId, Value)> {
    elaborate_loop(ctx, expr, id, None)
}

/// A `loop` against the type its place asks for.
pub fn check_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId, expected: &Value) -> Elab<TermId> {
    let (term, found) = elaborate_loop(ctx, expr, id, Some(expected))?;
    let origin = ctx.origin_of_expr(expr);
    // A `loop` is a value like any other, so a result type that is the same
    // former at arguments that differ takes a cast of `lang.md` 3.4.
    crate::expr::check_against(ctx, term, &found, expected, origin)
}

/// The two entry points are one walk; only where the result type comes from
/// differs (`lang.md` 2.14).
fn elaborate_loop(
    ctx: &mut Ctx,
    expr: ExprId,
    id: LoopId,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.ast().and_then(|ast| ast.loop_data(id)).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let outer = ctx.locals_len();
    let made = loop_term(ctx, expr, &data, expected);
    // A rebind inside the body does not reach the enclosing block
    // (`lang.md` 2.14).
    ctx.truncate_locals(outer);
    made
}

fn loop_term(
    ctx: &mut Ctx,
    expr: ExprId,
    data: &LoopData,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let loc = ctx.expr_loc(expr);
    let outer = ctx.locals_len();
    let base = ctx.env().clone();
    let level = ctx.fresh_level();
    let states = ctx
        .ast()
        .map_or(Vec::new(), |ast| ast.loop_states(data.states).to_vec());

    // 1. The state, left to right: each type with the state before it in
    // scope as binders, each start value with the states before it in scope
    // as the variables their start values make (`lang.md` 2.14).
    let mut declared: Vec<Declared> = Vec::with_capacity(states.len());
    let mut firsts: Vec<TermId> = Vec::with_capacity(states.len());
    let mut first_values: Vec<Value> = Vec::with_capacity(states.len());
    let mut starts: Vec<Start> = Vec::with_capacity(states.len());
    for state in &states {
        ctx.truncate_locals(outer);
        let name = ctx.name(state.name.sym);
        let (ty, first, written, class, at_firsts) = match state.ty {
            Some(written) => {
                // The prefix at the head of a state's type is what it
                // writes, as on any binder (`lang.md` 1.2 and 2.14).
                let (mark, written) = state_prefix(ctx, written)?;
                open_binders(ctx, &base, &declared)?;
                let made = a_type(ctx, written, level, origin).and_then(|ty| {
                    let value = ctx.eval(ty)?;
                    Ok((ty, crate::roles::class_here(ctx, &value)?))
                });
                ctx.truncate_locals(outer);
                let (ty, class) = made?;
                let class = crate::roles::effective(mark, class);
                // The first value sees the states before it at their first
                // values, so the type it is checked against is the declared
                // one there (`lang.md` 2.14).
                let env = base.extend(first_values.iter().cloned());
                let at_firsts = ctx.eval_in(&env, ty)?;
                push_starts(ctx, &starts);
                let first = match (state.start, class) {
                    // A state of class `0` with no start value is found by
                    // the checker at the entry (`lang.md` 2.14).
                    (None, Class4::Zero) => found_at_entry(ctx, state, &at_firsts, origin)?,
                    _ => first_value(ctx, state, Some(&at_firsts))?,
                };
                (ty, first, mark, class, at_firsts)
            }
            None => {
                // With no type, the type is the type of the first value under
                // the states before it as variables, so that a start value
                // that mentions one gives a type that follows it from turn to
                // turn (`lang.md` 2.14): `fuel = wf_nat(n = m)` with `i` in
                // `m`.
                push_starts(ctx, &starts);
                let (first, found) = first_value_of(ctx, state, None)?;
                let class = crate::roles::class_here(ctx, &found)?;
                ctx.truncate_locals(outer);
                open_binders(ctx, &base, &declared)?;
                let ty = match type_under_states(ctx, first) {
                    Some(ty) => ty,
                    None => ctx.quote(&found)?,
                };
                ctx.truncate_locals(outer);
                push_starts(ctx, &starts);
                (ty, first, Written::None, class, found)
            }
        };
        let value = ctx.eval(first)?;
        // The variable the start value makes, whose type stands under the
        // ones before it.
        let let_ty = ctx.quote(&at_firsts)?;
        starts.push(Start {
            sym: state.name.sym,
            name,
            ty: at_firsts,
            ty_term: let_ty,
            value: value.clone(),
        });
        firsts.push(first);
        first_values.push(value);
        // A loop is a runtime callee wherever it stands: a state that runs
        // is named at every `self`, and a state of class `0` is found or
        // given by name (`lang.md` 2.3 and 2.14).
        let mut binder = Binder::new(name, ty, written, class == Class4::Zero);
        binder.role = match class {
            Class4::Zero => Role::Implicit,
            _ => Role::Named,
        };
        declared.push(Declared {
            sym: Some(state.name.sym),
            binder,
        });
    }

    // 2. The result type, with the state in scope.
    ctx.truncate_locals(outer);
    open_binders(ctx, &base, &declared)?;
    // A loop writes no result type: it is the one its place asks for.
    let result = match expected {
        // The expected type is no function of the state, so it is written
        // out under the binders as it stands.
        Some(expected) => ctx.quote(expected)?,
        None => {
            // A loop with no exit and no type leaves this unsolved, which
            // is LUS2002 at the end of the definition (`lang.md` 2.14).
            ctx.truncate_locals(outer);
            let (_, ty) = ctx.fresh_type_meta(origin)?;
            open_binders(ctx, &base, &declared)?;
            ctx.quote(&ty)?
        }
    };

    // 3. How it ends. A loop that the structural check accepts owes nothing,
    // and neither does an `unbounded` one. One that the check refused is
    // elaborated again with a fuel whose measure the checker finds, from
    // the head of the loop (`lang.md` 2.14).
    ctx.truncate_locals(outer);
    let (fuel, search) = match !data.unbounded && ctx.is_fuelled(expr) {
        true => {
            open_binders(ctx, &base, &declared)?;
            let head = Head {
                self_name: data.label.map(|label| label.sym),
                states: declared.iter().filter_map(|one| one.sym).collect(),
                body: data.body,
            };
            let made = measure_search::begin(ctx, expr, &head, origin);
            ctx.truncate_locals(outer);
            let (built, search) = made?;
            (Some(built), Some(search))
        }
        false => (None, None),
    };

    let plan = Plan {
        origin,
        loc,
        name: match data.label {
            Some(label) => ctx.name(label.sym),
            None => ctx.no_name(),
        },
        sym: data.label.map(|label| label.sym),
        kind: FixKind::Loop,
        declared,
        result,
        fuel,
        search,
        unbounded: data.unbounded,
        body: data.body,
    };
    // The `Fix` stands under the variables the start values make, and is
    // entered with them, in order (`lang.md` 2.14).
    let levels = push_starts(ctx, &starts);
    let at_fix = ctx.env().clone();
    let made = assemble(ctx, &plan, &base)?;
    let mut entry = Vec::with_capacity(starts.len());
    for level in levels {
        let Some(ix) = level.to_index(ctx.depth()) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        entry.push(ctx.add(Term::Var(ix), origin));
    }
    let entered = Entry {
        firsts: &entry,
        values: &first_values,
        at_levels: true,
    };
    let (mut term, ty) = applied_fix(ctx, &plan, &base, &at_fix, &made, &entered)?;
    ctx.truncate_locals(outer);
    for (start, first) in starts.iter().zip(firsts.iter()).rev() {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name: start.name,
            ty: start.ty_term,
            written: Written::None,
            twin_of: None,
            value: *first,
            body: term,
        });
        term = ctx.add(Term::Let(id), origin);
    }
    Ok((term, ty))
}

/// The type of a start value with the states before it as variables and not
/// as the values they start at, written where the caller stands. The start
/// value was elaborated under the variables the start values make, which
/// stand at the same levels as those states. Nothing when the core cannot
/// type the term yet, as when an unknown in it is not solved; the type as it
/// stands at the start values is then the one the state takes.
fn type_under_states(ctx: &mut Ctx, first: TermId) -> Option<TermId> {
    let depth = ctx.depth();
    let term = lus_core::zonk::zonk(ctx.cx_mut(), depth, first).ok()?;
    let mut locals = ctx.scope_locals();
    let ty = {
        let (cx, levels) = ctx.core_mut();
        lus_core::check::typing::type_of(cx, levels, &mut locals, term).ok()?
    };
    ctx.quote(&ty).ok()
}

/// The variable one start value makes: the states after it see it in their
/// start values, and the `Fix` is entered with it (`lang.md` 2.14).
struct Start {
    /// The name of the state.
    sym: Symbol,
    /// The same, for printing.
    name: Name,
    /// Its type, under the start values before it.
    ty: Value,
    /// The same, written under those variables.
    ty_term: TermId,
    /// The start value.
    value: Value,
}

/// Brings the variables of the start values into scope, in order, and
/// gives their levels.
fn push_starts(ctx: &mut Ctx, starts: &[Start]) -> Vec<Lvl> {
    starts
        .iter()
        .map(|start| {
            ctx.push_defined(
                Some(start.sym),
                start.name,
                start.ty.clone(),
                start.value.clone(),
            )
        })
        .collect()
}

/// A `function` that calls itself and that the structural check refused,
/// with the fuel the checker makes (`lang.md` 2.14): the declared function,
/// with its own binders, around the call of an inner `Fix` that takes one
/// more binder, the fuel, entered with `wf_nat()`. A caller sees the declared
/// parameters only. A local function keeps its own `Fix`, which the call of
/// the inner one is the whole body of; the function a definition is keeps
/// its `Lam`, whose self name the inner `Fix` stands for.
pub fn function_with_fuel(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    local: bool,
    class: PiClass,
) -> Elab<(TermId, Value)> {
    function_with_fuel_named(ctx, expr, id, local, class, None)
}

/// The same, for a function that a forward declaration named: inside its own
/// cycle that name is read as the self name (`lang.md` 2.2), so a call by it
/// is a call of the function with the fuel. A label, when there is one, is
/// the name a call uses instead.
pub fn function_with_fuel_named(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
    local: bool,
    class: PiClass,
    forward: Option<Symbol>,
) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let loc = ctx.expr_loc(expr);
    let signature = function::signature_of_class(ctx, expr, id, class)?;
    let outer = signature.outer;
    // The function type stands outside the binders, so they go away while it
    // is read.
    ctx.truncate_locals(outer);
    let pi = ctx.eval(signature.pi)?;
    let Some(body) = data.body else {
        // `function.rs` asks for a fuel only for a function with a body.
        return Err(ElabError::Core(CoreError::BadId));
    };
    if !local {
        declare_signature(ctx, signature.pi)?;
    }
    let base = ctx.env().clone();
    let written = ctx
        .cx()
        .store()
        .telescope(signature.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut declared = Vec::with_capacity(written.len());
    for (binder, local) in written.iter().zip(signature.locals.iter()) {
        declared.push(Declared {
            sym: local.sym,
            binder: *binder,
        });
    }

    // The measure stands with the declared binders in scope, as the result
    // does.
    let self_sym = data.label.map(|name| name.sym).or(forward);
    function::open_signature(ctx, &signature);
    let head = Head {
        self_name: self_sym,
        states: declared.iter().filter_map(|one| one.sym).collect(),
        body,
    };
    let measure = measure_search::begin(ctx, expr, &head, origin);
    ctx.truncate_locals(outer);
    let (built, search) = measure?;
    let name = match self_sym {
        Some(sym) => ctx.name(sym),
        None => ctx.no_name(),
    };
    let plan = Plan {
        origin,
        loc,
        name,
        sym: self_sym,
        kind: FixKind::Function,
        declared,
        result: signature.result,
        fuel: Some(built),
        search: Some(search),
        unbounded: false,
        body,
    };

    // The declared function takes the declared binders and hands them to the
    // `Fix` with the first fuel (`lang.md` 2.14).
    let made: Elab<TermId> = (|ctx: &mut Ctx| {
        let (_, values) = open_binders(ctx, &base, &plan.declared)?;
        // A local function stays a `Fix` of its own, whose body stands under
        // its binders and then its name. The name is never called: every call
        // of the body goes to the inner `Fix`.
        if local {
            ctx.push_bound(None, name, pi.clone(), None);
        }
        let mut firsts = Vec::with_capacity(values.len());
        for value in &values {
            firsts.push(ctx.quote(value)?);
        }
        // The inner `Fix` stands under the binders of the declared function.
        let at_fix = ctx.env().clone();
        let made = assemble(ctx, &plan, &base)?;
        let entered = Entry {
            firsts: &firsts,
            values: &values,
            at_levels: false,
        };
        let (call, _) = applied_fix(ctx, &plan, &base, &at_fix, &made, &entered)?;
        if !local {
            return Ok(ctx.add(Term::Lam(signature.telescope, call), origin));
        }
        let fix = ctx.cx_mut().store_mut().add_fix(FixData {
            name,
            kind: FixKind::Function,
            telescope: signature.telescope,
            result: signature.result,
            body: call,
            unfold: Unfold::Transparent,
        });
        Ok(ctx.add(Term::Fix(fix), origin))
    })(ctx);
    ctx.truncate_locals(outer);
    Ok((made?, pi))
}

/// Declares the definition a fuelled function is the whole value of, with the
/// function type its signature writes, before the body is elaborated.
///
/// `function (binders) -> T { body }` is a function with a declared type
/// (`lang.md` 2.5), and a definition that fails keeps its declared type, so
/// the ones that mention it are still checked (`lang.md` section 8). A body
/// whose recursion no measure proves is such a failure. A definition that
/// has a global already, from a forward declaration, keeps it; a signature
/// that waits for the body to solve an unknown in it is declared by the body.
fn declare_signature(ctx: &mut Ctx, pi: TermId) -> Elab<()> {
    let Some(definition) = ctx.definition().copied() else {
        return Ok(());
    };
    if definition.global.is_some() || ctx.global_of_item(definition.item).is_some() {
        return Ok(());
    }
    if has_unsolved_meta(ctx.cx(), pi).is_some() {
        return Ok(());
    }
    let depth = ctx.depth();
    let pi = zonk(ctx.cx_mut(), depth, pi)?;
    let global = ctx.declare_item(definition.item, definition.name, pi, GlobalKind::Def);
    ctx.set_definition_global(global);
    Ok(())
}

/// A call whose callee is the name of an enclosing `loop`, or the self name of
/// a function whose fuel the checker makes: the state, and the fuel of the
/// next turn, which the checker owes (`lang.md` 2.14).
pub fn call_of_self(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    // `call.rs` sends only `self` or a bare name of a loop here.
    let found = match ctx.expr(callee) {
        Expr::Name(written) => ctx.lookup_local(written.sym),
        Expr::SelfFn => ctx.lookup_self(),
        _ => None,
    };
    let Some(at) = found else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(local) = ctx.local(at).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let LocalKind::SelfLoop(loop_data) = local.kind else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Value::Pi(closure, _) = ctx.force(&local.ty)? else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let state = ctx
        .cx()
        .store()
        .telescope(loop_data.state)
        .ok_or(CoreError::BadId)?
        .to_vec();

    let written = ctx.args(args);
    let matched = state_arguments(ctx, &closure.env, &state, &written, loop_data.kind, origin)?;
    let mut terms = matched.terms;
    let mut values = matched.values;

    // The fuel of the next turn: `below(y, p)`, where the type of the fuel
    // binder at the new arguments says what `y` is.
    if let (Some(below), Some(fuel)) = (loop_data.below, loop_data.fuel) {
        let before = ctx.hole_sites().len();
        let term = next_fuel(ctx, below, fuel, &closure.env, &values, origin)?;
        // The decrease this call owes is what the search for the measure
        // judges each candidate by (`lang.md` 2.14).
        if let Some(search) = loop_data.search {
            let owed: Vec<usize> = (before..ctx.hole_sites().len())
                .filter(|at| {
                    ctx.hole_sites()
                        .get(*at)
                        .is_some_and(|site| site.asked_by == Some(AskedBy::Measure))
                })
                .collect();
            for at in owed {
                ctx.note_search_site(search, at);
            }
        }
        values.push(ctx.eval(term)?);
        terms.push(term);
    }
    let result = ctx.close(&closure, &values)?;
    let Some(ix) = local.level.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let head = ctx.add(Term::Var(ix), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let term = ctx.add(Term::App(head, range), origin);
    // The call is a value like any other, so a result type that is the same
    // former at arguments that differ takes a cast of `lang.md` 3.4.
    let term = match expected {
        Some(expected) => crate::expr::check_against(ctx, term, &result, expected, origin)?,
        None => term,
    };
    Ok((term, result))
}

/// The state of the next turn: the arguments matched to the state binders.
///
/// A loop is a runtime callee wherever it stands; a `function` with a
/// measure is the callee its roles say (`lang.md` 2.3 and 2.14). The call is
/// from inside, so a default it leaves out is asked of the checker.
fn state_arguments(
    ctx: &mut Ctx,
    env: &Env,
    state: &[Binder],
    written: &[Arg],
    kind: FixKind,
    origin: Origin,
) -> Elab<Matched> {
    let binders = Binders {
        env: env.clone(),
        telescope: ctx.cx_mut().store_mut().add_telescope(state),
    };
    let call = Call {
        callee: match kind {
            FixKind::Loop => Some(Callee::Runtime),
            FixKind::Function => None,
        },
        name: None,
        inside: true,
        one_entry: false,
    };
    call::match_entries(
        ctx,
        &binders,
        written,
        origin,
        "this call of the loop",
        &call,
        None,
    )
}

// ---- the `Fix` --------------------------------------------------------------

/// Brings the binders of a plan into scope where the `Fix` stands and writes
/// their types out there. `base` is the environment the types were read in;
/// the `Fix` may stand deeper, and then each type is read again on the new
/// variables.
fn open_binders(
    ctx: &mut Ctx,
    base: &Env,
    declared: &[Declared],
) -> Elab<(Vec<Binder>, Vec<Value>)> {
    let mut binders = Vec::with_capacity(declared.len());
    let mut values = Vec::with_capacity(declared.len());
    for one in declared {
        let env = base.extend(values.iter().cloned());
        let binder = one.binder;
        let ty = ctx.eval_in(&env, binder.ty)?;
        let written = ctx.quote(&ty)?;
        let default = match binder.default {
            Some(default) => {
                let value = ctx.eval_in(&env, default)?;
                Some(ctx.quote(&value)?)
            }
            None => None,
        };
        let level = ctx.push_bound(one.sym, binder.name, ty, Some(binder.mark_shim()));
        values.push(Value::var(level));
        binders.push(binder.with_ty(written).with_default(default));
    }
    Ok((binders, values))
}

/// The `Fix` a plan makes, and the type of its fuel binder under its own
/// binders, which is what the first fuel and every call have to give.
struct Made {
    /// The `Fix` term.
    fix: TermId,
    /// The type of the fuel binder, under the binders of the `Fix`.
    fuel: Option<TermId>,
}

/// The `Fix` of a plan, built where the caller stands: the binders, the fuel,
/// the name, and the body under `acc(below) = fuel;`.
fn assemble(ctx: &mut Ctx, plan: &Plan, base: &Env) -> Elab<Made> {
    let here = ctx.locals_len();
    let at_fix = ctx.env().clone();
    let made = fix_term(ctx, plan, base, &at_fix);
    ctx.truncate_locals(here);
    made
}

fn fix_term(ctx: &mut Ctx, plan: &Plan, base: &Env, at_fix: &Env) -> Elab<Made> {
    let (mut binders, values) = open_binders(ctx, base, &plan.declared)?;
    let state = ctx.cx_mut().store_mut().add_telescope(&binders);
    let under_state = base.extend(values.iter().cloned());

    // The fuel is the last binder, erased: nothing of an `Acc` is there at
    // runtime (`lang.md` 2.8).
    let fuel = match &plan.fuel {
        Some(built) => {
            let ty = ctx.eval_in(&under_state, built.fuel)?;
            let written = ctx.quote(&ty)?;
            let name = ctx.no_name();
            let level = ctx.push_bound(None, name, ty.clone(), Some(Mark::Erased));
            binders.push(Binder::new(
                name,
                written,
                Written::from_mark(Mark::Erased),
                false,
            ));
            Some((level, ty, written))
        }
        None => None,
    };

    // The result stands under the binders and the fuel.
    let result_ty = ctx.eval_in(&under_state, plan.result)?;
    let result = ctx.quote(&result_ty)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let pi = ctx.add(Term::Pi(telescope, result, PiClass::Computed), plan.origin);
    let pi = ctx.eval_in(at_fix, pi)?;

    // The body stands under the binders and then the name, which is index
    // zero there. The fuel is opened right after, so `below` is the binder
    // that follows the name.
    let self_level = ctx.depth();
    let below = fuel.as_ref().map(|_| Lvl(self_level.0.saturating_add(1)));
    ctx.push_self_loop(
        plan.sym,
        plan.name,
        pi,
        SelfLoopData {
            kind: plan.kind,
            state,
            below,
            search: plan.search,
            fuel: fuel.as_ref().map(|(_, _, written)| *written),
        },
    );
    let body = match &fuel {
        Some((level, ty, _)) => open_fuel(ctx, plan, *level, ty, &result_ty)?,
        None => check(ctx, plan.body, &result_ty)?,
    };
    let id = ctx.cx_mut().store_mut().add_fix(FixData {
        name: plan.name,
        kind: plan.kind,
        telescope,
        result,
        body,
        // An `unbounded` loop is the one recursion the core takes on trust,
        // so its body is never unfolded (`lang.md` 2.14).
        unfold: match plan.unbounded {
            true => Unfold::Opaque,
            false => Unfold::Transparent,
        },
    });
    Ok(Made {
        fix: ctx.add(Term::Fix(id), plan.origin),
        fuel: fuel.map(|(_, _, written)| written),
    })
}

/// `acc(below) = fuel;` around the body: a `Match` on the fuel whose one
/// branch is the `acc` constructor (`lang.md` 2.8).
fn open_fuel(
    ctx: &mut Ctx,
    plan: &Plan,
    fuel: Lvl,
    fuel_ty: &Value,
    result: &Value,
) -> Elab<TermId> {
    let acc = measure::acc_type(ctx, plan.loc)?;
    let Value::TypeCon(found, params) = ctx.force(fuel_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    if found != acc {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let Some(ix) = fuel.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let scrutinee = ctx.add(Term::Var(ix), plan.origin);

    // The motive stands under one binder, the fuel. The type of a loop does
    // not speak of its fuel, so it is the result type whatever the branch
    // taught.
    let motive_name = ctx.no_name();
    let before = ctx.locals_len();
    ctx.push_bound(None, motive_name, fuel_ty.clone(), Some(Mark::Erased));
    let motive = ctx.quote(result);
    ctx.truncate_locals(before);
    let motive = motive?;

    let ctor = measure::acc_ctor(ctx, plan.loc)?;
    let fields = field_binders(ctx, ctor)?;
    let mut env = Env::empty().extend(params.iter().cloned());
    let mut names = Vec::with_capacity(fields.len());
    let mut whole: Vec<Value> = params.iter().cloned().collect();
    for field in &fields {
        let ty = ctx.eval_in(&env, field.ty)?;
        let level = ctx.push_bound(None, field.name, ty, Some(field.mark_shim()));
        env = env.push(Value::var(level));
        whole.push(Value::var(level));
        names.push(field.name);
    }
    // The branch has the hypothesis `Eq(fuel, .Acc(below))` after its field,
    // as every branch has (`lang.md` 2.6). It says nothing a hole reads.
    let hypotheses = match ctx.cx().signature().builtins().eq {
        Some(eq) => {
            let taken = Value::Ctor(ctor, whole.into());
            let args = vec![fuel_ty.clone(), Value::var(fuel), taken];
            let ty = Value::TypeCon(eq, args.into());
            let term = ctx.quote(&ty)?;
            let name = ctx.no_name();
            ctx.push_bound(None, name, ty, Some(Mark::Erased));
            vec![Binder::new(name, term, Written::Ghost, false)]
        }
        None => Vec::new(),
    };
    let body = check(ctx, plan.body, result);
    ctx.truncate_locals(before);
    let body = body?;
    let names = ctx.cx_mut().store_mut().add_names(&names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
    let branches = ctx.cx_mut().store_mut().add_branches(&[BranchData {
        ctor: Some(ctor),
        names,
        hypotheses,
        body,
    }]);
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(acc),
        motive_name,
        motive,
        branches,
        default: None,
    });
    Ok(ctx.add(Term::Match(id), plan.origin))
}

/// The binders of the fields of a constructor, under the parameters of its
/// type.
fn field_binders(ctx: &Ctx, ctor: CtorId) -> Elab<Vec<Binder>> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(binders) = ctx.cx().store().telescope(decl.fields) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(binders.to_vec())
}

/// What the `Fix` of a plan is entered with.
struct Entry<'e> {
    /// The first argument of each binder, as terms where the call stands.
    firsts: &'e [TermId],
    /// The same, as values.
    values: &'e [Value],
    /// True when each first argument is the variable at the level its binder
    /// had where the measure was made: the variables the start values of a
    /// `loop` make stand where its states stood (`lang.md` 2.14).
    at_levels: bool,
}

/// The value of the whole form: the `Fix` applied to the first values and,
/// with a measure, to the first fuel (`lang.md` 2.14). `at_fix` is the
/// environment the `Fix` stands in, which its binders stand on.
fn applied_fix(
    ctx: &mut Ctx,
    plan: &Plan,
    base: &Env,
    at_fix: &Env,
    made: &Made,
    entry: &Entry,
) -> Elab<(TermId, Value)> {
    let under_firsts = base.extend(entry.values.iter().cloned());
    let mut args = entry.firsts.to_vec();
    if let (Some(built), Some(fuel)) = (&plan.fuel, made.fuel) {
        // The first fuel is the measure at the first values, made accessible:
        // `wf_nat(m)`. Where the variables of the start values stand at the
        // levels of the states, the measure written over the states is the
        // measure over them. Written out from the values instead, it would
        // copy each start value into the fuel, and a call in one would stand
        // twice, once where the source does not write it.
        let at_firsts = match entry.at_levels {
            true => built.value,
            false => {
                let value = ctx.eval_in(&under_firsts, built.value)?;
                ctx.quote(&value)?
            }
        };
        let (term, found) = measure::first_fuel(ctx, at_firsts, plan.loc, plan.origin)?;
        // What the `Fix` asks for at the first values is what the first fuel
        // has to prove, so a fuel that does not fit is an error here and no
        // ill-typed term downstream.
        let wanted = ctx.eval_in(&at_fix.extend(entry.values.iter().cloned()), fuel)?;
        ctx.unify(plan.origin, &found, &wanted)?;
        args.push(term);
    }
    // A loop with no state and no fuel is the `Fix` itself, and a call with
    // no argument is no call.
    let term = match args.is_empty() {
        true => made.fix,
        false => {
            let range = ctx.cx_mut().store_mut().add_terms(&args);
            ctx.add(Term::App(made.fix, range), plan.origin)
        }
    };
    let ty = ctx.eval_in(&under_firsts, plan.result)?;
    Ok((term, ty))
}

// ---- the pieces of the source -----------------------------------------------

/// One type of a `loop`: a state type or the result, which stand in an erased
/// position and each at a level of their own, at most the level of the whole
/// (`lang.md` 1.4).
fn a_type(ctx: &mut Ctx, written: ExprId, whole: LevelId, origin: Origin) -> Elab<TermId> {
    let here = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let made = check(ctx, written, &Value::Sort(here, SortClass::Any));
    ctx.set_position(was);
    let made = made?;
    ctx.level_le(here, whole, origin)?;
    Ok(made)
}

/// The mark at the head of a state's type, and the type under it. `*` there
/// says what the class of the type says already, and is LUS2018
/// (`lang.md` 1.2).
fn state_prefix(ctx: &Ctx, written: ExprId) -> Elab<(Written, ExprId)> {
    let Some(ast) = ctx.ast() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let prefix = function::read_prefix(ast, written);
    let Some((mark, at)) = prefix.mark else {
        return Ok((Written::None, written));
    };
    match mark {
        AstMark::Zero => Ok((Written::Ghost, prefix.ty)),
        AstMark::One => Ok((Written::Once, prefix.ty)),
        AstMark::Many => Err(function::plain_prefix_error(
            ctx,
            at,
            "`*` at the head of a state's type says what its class says already: leave it out",
        )),
    }
}

/// A state of class `0` with no start value: the checker finds it at the
/// entry, as an implicit binder of a call is found (`lang.md` 2.14).
fn found_at_entry(ctx: &mut Ctx, state: &LoopState, ty: &Value, origin: Origin) -> Elab<TermId> {
    let was = ctx.set_position(Position::Erased);
    let made = ctx.fresh_meta(ty, origin);
    ctx.set_position(was);
    let (term, value) = made?;
    if let Value::Flex(meta, _) = &value {
        let name = ctx.text(state.name.sym).to_string();
        let write = format!("{name} = ...");
        ctx.note_left_out(*meta, crate::ctx::LeftOut { name, write });
        if crate::holes::decides_a_hole(ctx.cx(), ty, 0).is_some() {
            ctx.hole_for_left_out(&value, origin);
        }
    }
    Ok(term)
}

/// The first value of a state variable, against its declared type when it has
/// one.
fn first_value(ctx: &mut Ctx, state: &LoopState, ty: Option<&Value>) -> Elab<TermId> {
    let (term, _) = first_value_of(ctx, state, ty)?;
    Ok(term)
}

/// The same, with the type it turned out to have. Without `= e` the first
/// value is the variable of the same name outside the loop
/// (`lang.md` 2.14).
fn first_value_of(ctx: &mut Ctx, state: &LoopState, ty: Option<&Value>) -> Elab<(TermId, Value)> {
    if let Some(written) = state.start {
        return match ty {
            Some(ty) => Ok((check(ctx, written, ty)?, ty.clone())),
            None => infer(ctx, written),
        };
    }
    let origin = ctx.origin_of_span(state.name.span);
    // The name stands outside the loop and is read there as any other use of
    // it, so a record something rebound is put together again
    // (`lang.md` 2.10).
    let (term, found) = value_of_bare_name(ctx, state.name, ty)?;
    if let Some(ty) = ty {
        ctx.unify(origin, &found, ty)?;
        return Ok((term, ty.clone()));
    }
    Ok((term, found))
}

/// The fuel a call of the name passes: `below(y, p)`, with `y` the measure of
/// the next turn and `p` the proof that it went down (`lang.md` 2.8).
fn next_fuel(
    ctx: &mut Ctx,
    below: Lvl,
    fuel: TermId,
    base: &Env,
    values: &[Value],
    origin: Origin,
) -> Elab<TermId> {
    // `below` is the field of the `acc` the body took apart, which is the
    // binder that follows the name of the loop.
    let Some(ty) = ctx
        .locals()
        .iter()
        .find(|local| local.kind.binds() && local.level == below)
        .map(|local| local.ty.clone())
    else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Value::Pi(closure, _) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let [smaller_ty, proof_ty] = binders.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let was = ctx.set_position(Position::Erased);
    let made: Elab<(TermId, TermId)> = (|ctx: &mut Ctx| {
        // `y` is the measure of the next turn. The fuel binder at the new
        // arguments is `Acc(T, less, m)`, and `Acc` holds the measure at its
        // third parameter, so that `m` is what `y` stands for.
        let y_ty = ctx.eval_in(&closure.env, smaller_ty.ty)?;
        let (y, y_value) = ctx.fresh_meta(&y_ty, origin)?;
        let at_arguments = ctx.eval_in(&base.extend(values.iter().cloned()), fuel)?;
        let Value::TypeCon(_, params) = ctx.force(&at_arguments)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some(measure) = params.get(2).cloned() else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        ctx.unify(origin, &y_value, &measure)?;
        // The proof stands after `y`, so it speaks of the measure of the next
        // turn and of the one of this turn.
        let env = closure.env.extend([y_value.clone()]);
        let goal = ctx.eval_in(&env, proof_ty.ty)?;
        // The checker owes the proof, and a hole is what it owes
        // (`lang.md` 2.14 and section 3). The measure asked for it, which is
        // what its error says when it fails.
        let proof = ctx.hole_asked_by(&goal, origin, Some(AskedBy::Measure))?.0;
        // What `below` gives is the fuel of the next turn, and the `Fix`
        // asks for its binder at the new arguments: a fuel that does not fit
        // is an error here and no ill-typed term downstream.
        let proof_value = ctx.eval(proof)?;
        let found = ctx.close(&closure, &[y_value, proof_value])?;
        ctx.unify(origin, &found, &at_arguments)?;
        Ok((y, proof))
    })(ctx);
    ctx.set_position(was);
    let (y, proof) = made?;
    let Some(ix) = below.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let head = ctx.add(Term::Var(ix), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[y, proof]);
    Ok(ctx.add(Term::App(head, range), origin))
}
