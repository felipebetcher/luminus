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
//! elaborated with the binders before them in scope as locals, and each is
//! closed over those locals once it is made: it stands under the binders of
//! the `Fix`, the first outermost. The `Fix` opens them again on locals of
//! its own, which is what [`open_binders`] does, so it may stand deeper than
//! the scope that wrote them: for a `function` it stands under the declared
//! binders of the `Lam`.

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, LevelId, LocalId, Lvl, Mark, MetaId, Name, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, PiClass, ScopeArg, SortClass, Term,
    Unfold, Written,
};
use lus_core::value::{Env, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Expr, ExprId, FunctionId, NodeId, Stmt};
use lus_syntax::ast::{LoopData, LoopId, LoopState, Range};
use lus_syntax::intern::Symbol;

use crate::call::{self, Binders, Call, Matched};
use crate::ctx::{Ctx, LetBound, LocalKind, LocalsMark, Position, SelfLoopData};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer, value_of_bare_name};
use crate::function;
use crate::holes::AskedBy;
use crate::measure::{self, Built};
use crate::measure_search::{self, Head};
use crate::meets::{self, Leaving};
use crate::roles::Callee;
use lus_core::class::Class4;
use lus_core::library::Known;
use lus_core::term::Role;
use lus_syntax::ast::Mark as AstMark;

/// One binder of the function a `loop` or a fuelled `function` stands for:
/// how it is written, and its type under the binders before it.
struct Declared {
    /// Its name as the source wrote it, for a name in the body to find.
    sym: Option<Symbol>,
    /// Whether it is a token from outside that the loop captures: no state
    /// the source wrote, though its name reaches it in the body.
    captured: bool,
    /// The binder as it was declared, its type and its default closed over
    /// the binders before it. Loop state carries no mark, so it is `0` until
    /// the usage pass infers it (`lang.md` 1.2).
    binder: Binder,
}

/// Everything the `Fix` of a `loop` or of a fuelled `function` is built from,
/// as the scope that wrote it left it.
struct Plan<'r> {
    /// Where the whole form is written.
    origin: Origin,
    /// The same, as a place in the source.
    loc: Loc,
    /// The name the body calls itself by, for printing.
    name: Name,
    /// That name as the source wrote it, when there is one.
    sym: Option<Symbol>,
    /// The name a forward declaration gave a labelled function, which a
    /// call inside its cycle uses as well (`lang.md` 2.2).
    forward: Option<Symbol>,
    /// Which statement made it (`lang.md` 2.8 and 2.14).
    kind: FixKind,
    /// The binders, with their types under the ones before them.
    declared: Vec<Declared>,
    /// The result type, closed over those binders.
    result: TermId,
    /// What the measure asks for, each term closed over the binders, or
    /// `None` when the recursion owes no fuel: an `unbounded` loop, or one
    /// the structural check accepts.
    fuel: Option<Built>,
    /// The search for the measure of the fuel.
    search: Option<u32>,
    /// Whether the loop says `unbounded`, which the core takes on trust and
    /// never unfolds (`lang.md` 2.14).
    unbounded: bool,
    /// The body.
    body: ExprId,
    /// For a loop with hidden states: what its exits give.
    exit: Option<Exit<'r>>,
}

/// What the exits of a loop with hidden states give (`lang.md` 2.14).
struct Exit<'r> {
    /// The result alone, closed over the binders.
    value: TermId,
    /// The locals from outside that the body changes.
    carried: Vec<Carried<'r>>,
    /// The expressions in tail position of the body that leave the loop.
    leaves: Vec<ExprId>,
    /// Whether the exits give the tuple of the value of the loop and of
    /// what it gives back.
    wraps: bool,
    /// The tokens the loop captures, and which of them an exit gives back.
    tokens: Hidden<'r>,
}

/// The tokens a loop captures (`lang.md` 2.14): each is a state the source
/// does not write, found at every `self`.
#[derive(Clone, Default)]
struct Hidden<'r> {
    /// The tokens, in the order of their states.
    all: Vec<Leaving<'r>>,
    /// For each, whether an exit gives it back beside the value of the
    /// loop: the value of the loop takes the others.
    back: Vec<bool>,
    /// For each that the value takes, the first exit that was seen to.
    took: Vec<Option<Loc>>,
    /// Whether the exits of the loop are ends of a path around it, which
    /// asks there what it leaves: the loop then passes its tokens on.
    passes_on: bool,
    /// The `Host` a state of the loop carries, which every exit gives back
    /// after the tokens it captured: no hidden state, since the state
    /// carries it from turn to turn (`lang.md` 2.14, 4.2).
    states_back: Vec<Leaving<'r>>,
}

impl<'r> Hidden<'r> {
    /// The tokens an exit gives back.
    fn given_back(&self) -> Vec<Leaving<'r>> {
        self.all
            .iter()
            .zip(&self.back)
            .filter(|(_, back)| **back)
            .map(|(token, _)| token.clone())
            .chain(self.states_back.iter().cloned())
            .collect()
    }

    /// Every token an exit gives back or the value takes, captured first,
    /// with whether an exit gives it back.
    fn at_exits(&self) -> (Vec<Leaving<'r>>, Vec<bool>, Vec<Option<Loc>>) {
        let mut all = self.all.clone();
        all.extend(self.states_back.iter().cloned());
        let mut back = self.back.clone();
        back.extend(self.states_back.iter().map(|_| true));
        let mut took = self.took.clone();
        took.extend(self.states_back.iter().map(|_| None));
        (all, back, took)
    }
}

/// A `loop` whose type nothing says.
///
/// # Cost
///
/// One [`elaborate_loop`], which elaborates the body of the loop twice when it
/// finds a local from outside that the body changes or a token it captures (once
/// to find them, once with them as states), and once more for each captured token
/// that a value of the loop turns out to take. A loop inside a loop is elaborated
/// that many times for each pass of the outer one, so a nest of `d` loops that
/// each carry something elaborates the innermost body up to `2^d` times. When the
/// structural check refused the loop, [`crate::measure_search`] runs on top of
/// this. Each state reopens the binders before it ([`open_binders`], which
/// evaluates and quotes every earlier type), so the states of one loop cost the
/// cube of their number.
///
/// # Called by
///
/// [`crate::expr::infer`].
pub fn infer_loop<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: LoopId,
) -> Elab<'r, (TermId, Value<'r>)> {
    if let Some(found) = crate::block::in_front_value(ctx, expr)? {
        return Ok(found);
    }
    crate::machine::loop_here(ctx, expr)?;
    let (term, ty, _) = elaborate_loop(ctx, expr, id, None)?;
    Ok((term, ty))
}

/// A `loop` against the type its place asks for.
///
/// # Cost
///
/// As [`infer_loop`], and in addition one `check_against` of the term against
/// `expected`, which converts the two types.
///
/// # Called by
///
/// `crate::expr::check_form`.
pub fn check_loop<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: LoopId,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    if let Some((term, found)) = crate::block::in_front_value(ctx, expr)? {
        return crate::expr::check_against(ctx, term, &found, expected, origin);
    }
    crate::machine::loop_here(ctx, expr)?;
    let (term, found, fronted) = elaborate_loop(ctx, expr, id, Some(expected))?;
    // In front of its statement, the loop gives the tuple of its value, of
    // the type asked for, and of its hidden states.
    if fronted {
        return Ok(term);
    }
    // A `loop` is a value like any other, so a result type that is the same
    // former at arguments that differ takes a cast of `lang.md` 3.4.
    crate::expr::check_against(ctx, term, &found, expected, origin)
}

/// The two entry points are one walk; only where the result type comes from
/// differs (`lang.md` 2.14).
///
/// With no type asked, an exit makes it (`lang.md` 2.13). An exit whose type
/// names a value bound inside the loop is left out of that: the value is out
/// of scope after the loop. When another exit made the type, the loop is
/// read again against it, which checks the ones left out; when none did, the
/// first one left out gives its error, with the type to declare written out.
///
/// # Cost
///
/// One [`loop_term`]. A loop with an exit left out costs a second one, and a
/// rewind between the two.
fn elaborate_loop<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: LoopId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>, bool)> {
    let Some(data) = ctx.ast().and_then(|ast| ast.loop_data(id)).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let outer = ctx.mark();
    // A type asked that is still unknown is made by the exits as well.
    let unknown = match expected {
        None => Some(None),
        Some(ty) => match ctx.force(ty)? {
            Value::Flex(meta, _) => Some(Some((meta, *ty))),
            _ => None,
        },
    };
    let Some(meta) = unknown else {
        let made = loop_term(ctx, expr, &data, expected);
        // A rebind inside the body does not reach the enclosing block
        // (`lang.md` 2.14).
        ctx.truncate(outer);
        return made;
    };
    let checkpoint = ctx.checkpoint();
    let inside = ctx.mark();
    ctx.loop_types().push(LoopType {
        meta,
        inside,
        skipped: None,
    });
    let made = loop_term(ctx, expr, &data, expected);
    let frame = ctx.loop_types().pop();
    ctx.truncate(outer);
    let Some(LoopType {
        meta: Some((_, unknown)),
        skipped: Some(skipped),
        ..
    }) = frame
    else {
        return made;
    };
    let found = ctx.force(&unknown)?;
    if matches!(found, Value::Flex(..)) {
        ctx.rewind(checkpoint);
        return Err(skipped);
    }
    let ty = ctx.quote(&found)?;
    let depth = Lvl(0);
    let ty = zonk(ctx.cx_mut(), depth, ty)?;
    ctx.note_kept_terms();
    ctx.rewind(checkpoint);
    crate::block::front_unmade(ctx, expr);
    let ty = ctx.eval(ty)?;
    // The unknown the place asked with is that type too.
    if let Some(asked) = expected {
        let origin = ctx.origin_of_expr(expr);
        ctx.unify(origin, asked, &ty)?;
    }
    let made = loop_term(ctx, expr, &data, Some(&ty));
    ctx.truncate(outer);
    made
}

/// A loop with no type asked, while its exits make it (`lang.md` 2.13).
pub struct LoopType<'r> {
    /// The unknown the loop's type is in the pass being read.
    pub(crate) meta: Option<(MetaId, Value<'r>)>,
    /// The scope where the loop stands: a local the mark does not keep is
    /// bound inside it.
    pub(crate) inside: LocalsMark,
    /// The first exit left out, with why its type cannot be the loop's.
    pub(crate) skipped: Option<ElabError<'r>>,
}

/// Where the loop stands whose type is `meta`, when its exits make it: an
/// exit whose type names a value bound inside that loop is then left out
/// (`lang.md` 2.13).
///
/// # Cost
///
/// A scan of the stack of loop types from the innermost, linear in the
/// number of loops around.
pub(crate) fn makes_a_loop_type<'r>(ctx: &mut Ctx<'_, 'r>, meta: MetaId) -> Option<LocalsMark> {
    ctx.loop_types()
        .iter()
        .rev()
        .find(|frame| frame.meta.as_ref().is_some_and(|(id, _)| *id == meta))
        .map(|frame| frame.inside)
}

/// Notes an exit left out of the type of the loop whose type is `meta`.
///
/// # Cost
///
/// As [`makes_a_loop_type`]: a scan of the stack of loop types.
pub(crate) fn skip_exit<'r>(ctx: &mut Ctx<'_, 'r>, meta: MetaId, why: ElabError<'r>) {
    let frame = ctx
        .loop_types()
        .iter_mut()
        .rev()
        .find(|frame| frame.meta.as_ref().is_some_and(|(id, _)| *id == meta));
    if let Some(frame) = frame
        && frame.skipped.is_none()
    {
        frame.skipped = Some(why);
    }
}

/// One elaboration of a loop, with the hidden states it carries.
struct Pass<'r> {
    /// The loop's term.
    term: TermId,
    /// Its type: the result, or the tuple of the result and of the hidden
    /// states.
    ty: Value<'r>,
    /// The result alone, when the type is that tuple.
    value_ty: Option<Value<'r>>,
    /// The changes the body left to cells and locals from outside it.
    changes: Vec<crate::changes::Rebind<'r>>,
    /// The tokens from outside that the body used, when the pass carried
    /// none.
    captured: Vec<Leaving<'r>>,
    /// For each token the pass carried, the first exit whose value took it.
    took: Vec<Option<Loc>>,
    /// The `Host` each state carries, as an exit gives it back.
    host_states: Vec<Leaving<'r>>,
}

/// One state of a loop, as [`loop_pass`] declares it.
enum StateOf<'s, 'r> {
    /// A state the source wrote.
    Written(&'s LoopState),
    /// A local from outside that the body changes.
    Carried(&'s Carried<'r>),
    /// A token from outside that the body uses.
    Token(&'s Leaving<'r>),
}

/// The arguments that read a term written under the variables of the start
/// values as one written under the states: each such variable is the state
/// at its place (`lang.md` 2.14).
fn starts_as_states<'r>(
    ctx: &mut Ctx<'_, 'r>,
    starts: &[LocalId],
    states: &[LocalId],
) -> Vec<ScopeArg> {
    starts
        .iter()
        .zip(states)
        .map(|(start, state)| ScopeArg {
            local: *start,
            term: ctx.add(Term::Free(*state), Origin::CHECKER),
        })
        .collect()
}

/// Each term of a measure closed over the binders it was made under.
fn close_built<'r>(ctx: &mut Ctx<'_, 'r>, built: Built, over: &[LocalId]) -> Elab<'r, Built> {
    Ok(Built {
        ty: ctx.close_over(built.ty, over)?,
        less: ctx.close_over(built.less, over)?,
        value: ctx.close_over(built.value, over)?,
        all: ctx.close_over(built.all, over)?,
        fuel: ctx.close_over(built.fuel, over)?,
    })
}

fn loop_pass<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    data: &LoopData,
    expected: Option<&Value<'r>>,
    (carried, wraps): (&[Carried<'r>], bool),
    tokens: &Hidden<'r>,
) -> Elab<'r, Pass<'r>> {
    let origin = ctx.origin_of_expr(expr);
    let loc = ctx.expr_loc(expr);
    let outer = ctx.mark();
    let level = ctx.fresh_level();
    let states = ctx
        .ast()
        .map_or(Vec::new(), |ast| ast.loop_states(data.states).to_vec());

    // 1. The state, left to right: each type with the state before it in
    // scope as binders, each start value with the states before it in scope
    // as the variables their start values make (`lang.md` 2.14). The
    // states the source wrote come first, then the hidden ones.
    let mut declared: Vec<Declared> = Vec::with_capacity(states.len());
    let mut firsts: Vec<TermId> = Vec::with_capacity(states.len());
    let mut first_values: Vec<Value> = Vec::with_capacity(states.len());
    let mut starts: Vec<Start> = Vec::with_capacity(states.len());
    let mut host_states: Vec<Leaving> = Vec::new();
    let hidden = carried.iter().map(StateOf::Carried);
    let hidden = hidden.chain(tokens.all.iter().map(StateOf::Token));
    let all: Vec<StateOf<'_, 'r>> = states.iter().map(StateOf::Written).chain(hidden).collect();
    for state in all {
        ctx.truncate(outer);
        let captured = matches!(state, StateOf::Token(_));
        let (start, first, binder, sym) = match state {
            StateOf::Written(state) => {
                let name = ctx.name(state.name.sym);
                let (ty, first, written, class, at_firsts) = match state.ty {
                    Some(written) => {
                        // The prefix at the head of a state's type is what it
                        // writes, as on any binder (`lang.md` 1.2 and 2.14).
                        let whole = written;
                        let (mark, written) = state_prefix(ctx, written)?;
                        let (_, before, _) = open_binders(ctx, &declared)?;
                        let made = a_type(ctx, written, level, origin).and_then(|ty| {
                            let value = ctx.eval(ty)?;
                            let class = crate::roles::class_here(ctx, &value)?;
                            // `tracked` fits the types the table of `lang.md` 1.2
                            // gives it, on a state as on any binder.
                            if mark == Written::Tracked
                                && let Some(ast) = ctx.ast()
                            {
                                let prefix = function::read_prefix(ast, whole);
                                function::mark_on(ctx, &prefix, &value, class)?;
                            }
                            Ok((ctx.close_over(ty, &before)?, class))
                        });
                        ctx.truncate(outer);
                        let (ty, class) = made?;
                        let class = crate::roles::effective(mark, class);
                        // The first value sees the states before it at their first
                        // values, so the type it is checked against is the declared
                        // one there (`lang.md` 2.14).
                        let env =
                            Env::empty().extend(ctx.cx().region(), first_values.iter().cloned());
                        let at_firsts = ctx.eval_in(&env, ty)?;
                        push_starts(ctx, &mut starts);
                        let first = match (state.start, class) {
                            // A state of class `0` with no start value is found by
                            // the checker at the entry (`lang.md` 2.14).
                            (None, Class4::Zero) => found_at_entry(ctx, state, &at_firsts, origin)?,
                            // A token with no start value is found by the search
                            // at the entry (`lang.md` 2.14). A variable of its
                            // name is the one it starts from while its token is
                            // there: one a call took is no start, and the token
                            // the call gave back is found in its place.
                            (None, Class4::Tracked) if !named_token_here(ctx, state.name.sym) => {
                                let name = ctx.text(state.name.sym).to_string();
                                crate::tokens::found(ctx, &name, &at_firsts, origin)?
                            }
                            // The start value of a state of class `0` stands in an
                            // erased position, as an argument for an erased binder
                            // does (`lang.md` 1.3): an array there is the list of
                            // the contents of its cells (`lang.md` 2.10).
                            (_, Class4::Zero) => {
                                let was = ctx.set_position(Position::Erased);
                                let first = first_value(ctx, state, Some(&at_firsts));
                                ctx.set_position(was);
                                first?
                            }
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
                        let made_by = push_starts(ctx, &mut starts);
                        let (first, found) = first_value_of(ctx, state, None)?;
                        let class = crate::roles::class_here(ctx, &found)?;
                        ctx.truncate(outer);
                        let (_, before, _) = open_binders(ctx, &declared)?;
                        let as_states = starts_as_states(ctx, &made_by, &before);
                        let ty = match type_under_states(ctx, first, &as_states) {
                            Some(ty) => ty,
                            None => {
                                let written = ctx.quote(&found)?;
                                lus_core::abstraction::substitute_locals(
                                    ctx.cx_mut(),
                                    written,
                                    &as_states,
                                )?
                            }
                        };
                        let ty = ctx.close_over(ty, &before)?;
                        ctx.truncate(outer);
                        push_starts(ctx, &mut starts);
                        (ty, first, Written::None, class, found)
                    }
                };
                let value = ctx.eval(first)?;
                // The variable the start value makes, whose type stands under the
                // ones before it.
                let let_ty = ctx.quote(&at_firsts)?;
                let start = Start {
                    sym: Some(state.name.sym),
                    name,
                    ty: at_firsts,
                    ty_term: let_ty,
                    value,
                    // The first value is held as the state is: `tracked`
                    // holds its tokens (`lang.md` 2.4), `0` erases it, and `1`
                    // counts it once (`lang.md` 1.2 and 2.14).
                    written,
                    local: None,
                };
                // A loop is a runtime callee wherever it stands: a state that runs
                // is named at every `self`, and a state of class `0` is found or
                // given by name (`lang.md` 2.3 and 2.14).
                let mut binder = Binder::new(name, ty, written, class == Class4::Zero);
                binder.role = match class {
                    Class4::Zero => Role::Implicit,
                    // A token is found, or given by name (`lang.md` 2.3).
                    Class4::Tracked => Role::Found,
                    _ => Role::Named,
                };
                (start, first, binder, Some(state.name.sym))
            }
            // A local from outside that the body changes is a hidden state:
            // each turn sees its own, with no fact from the turns before
            // (`lang.md` 2.14 "Writes"). Its type is one of the scope around
            // the loop, so it names no state before it.
            StateOf::Carried(one) => {
                let ty = ctx.quote(&one.ty)?;
                push_starts(ctx, &mut starts);
                let first = carried_now(ctx, one, origin)?;
                let value = ctx.eval(first)?;
                let start = Start {
                    sym: None,
                    name: one.name,
                    ty: one.ty,
                    ty_term: ty,
                    value,
                    written: Written::None,
                    local: None,
                };
                let zero = crate::roles::class_here(ctx, &one.ty)? == Class4::Zero;
                let mut binder = Binder::new(one.name, ty, Written::None, zero);
                binder.role = match zero {
                    true => Role::Implicit,
                    false => Role::Named,
                };
                (start, first, binder, Some(one.sym))
            }
            // A token from outside that the body uses is a state too: it is
            // given at the entry as it is found there, and found again at
            // every `self` (`lang.md` 2.14). Its type is one of the scope
            // around the loop as well.
            StateOf::Token(one) => {
                let Some((root, steps)) = &one.path else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                let ty = ctx.quote(&one.ty)?;
                push_starts(ctx, &mut starts);
                let mut first = ctx.add(Term::Free(*root), origin);
                for (number, name) in steps {
                    first = ctx.add(Term::Proj(first, *number, *name), origin);
                }
                let fields = steps.iter().map(|(number, _)| *number).collect();
                crate::tokens::went(ctx, *root, fields, loc, "loop");
                let value = ctx.eval(first)?;
                let written = one.written(ctx)?;
                let start = Start {
                    sym: None,
                    name: one.name,
                    ty: one.ty,
                    ty_term: ty,
                    value,
                    written,
                    local: None,
                };
                let mut binder = Binder::new(one.name, ty, written, false);
                binder.role = Role::Found;
                // In the body the token's name reaches the loop's binder,
                // which holds it from turn to turn, not the one outside.
                let named = match steps.is_empty() {
                    true => ctx
                        .local_of(*root)
                        .filter(|local| local.kind.binds())
                        .and_then(|local| local.sym),
                    false => None,
                };
                (start, first, binder, named)
            }
        };
        firsts.push(first);
        first_values.push(start.value);
        if let Some(sym) = start.sym {
            let text = ctx.text(sym).to_string();
            if let Some(host) = meets::host_of_state(ctx, start.name, text, &start.ty)? {
                host_states.push(host);
            }
        }
        starts.push(start);
        declared.push(Declared {
            sym,
            captured,
            binder,
        });
    }

    // 2. The result type. A loop writes no result type: it is the one its
    // place asks for, which stands outside the loop and names no state.
    ctx.truncate(outer);
    let result = match expected {
        Some(expected) => ctx.quote(expected)?,
        None => {
            // A loop with no exit and no type leaves this unsolved, which
            // is LUS2002 at the end of the definition (`lang.md` 2.14).
            let (_, ty) = ctx.fresh_type_meta(origin)?;
            if let Value::Flex(meta, _) = &ty
                && let Some(frame) = ctx.loop_types().last_mut()
            {
                frame.meta = Some((*meta, ty));
            }
            ctx.quote(&ty)?
        }
    };
    // With hidden states, the `Fix` gives the tuple of the result and of
    // each of them as the exit leaves it.
    // A loop that gives nothing back gives its value alone.
    let given_back = tokens.given_back();
    let wraps = wraps && (!carried.is_empty() || !given_back.is_empty());
    let (result, exit) = match (
        carried.is_empty() && tokens.all.is_empty() && tokens.states_back.is_empty(),
        wraps,
    ) {
        (true, _) => (result, None),
        (false, wraps) => {
            let tuple = match wraps {
                true => carried_tuple(ctx, result, carried, &given_back, origin)?,
                false => result,
            };
            let exit = Exit {
                value: result,
                carried: carried.to_vec(),
                leaves: exit_leaves(ctx, data.body),
                wraps,
                tokens: tokens.clone(),
            };
            (tuple, Some(exit))
        }
    };

    // 3. How it ends. A loop that the structural check accepts owes nothing,
    // and neither does an `unbounded` one. One that the check refused is
    // elaborated again with a fuel whose measure the checker finds, from
    // the head of the loop (`lang.md` 2.14).
    ctx.truncate(outer);
    let (fuel, search) = match !data.unbounded && ctx.is_fuelled(expr) {
        true => {
            let (_, over, _) = open_binders(ctx, &declared)?;
            let head = Head {
                self_names: data.label.map(|label| label.sym).into_iter().collect(),
                states: declared
                    .iter()
                    .filter(|one| !one.captured)
                    .filter_map(|one| one.sym)
                    .collect(),
                body: data.body,
            };
            let made = measure_search::begin(ctx, expr, &head, origin)
                .and_then(|(built, search)| Ok((close_built(ctx, built, &over)?, search)));
            ctx.truncate(outer);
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
        forward: None,
        kind: FixKind::Loop,
        declared,
        result,
        fuel,
        search,
        unbounded: data.unbounded,
        body: data.body,
        exit,
    };
    // The `Fix` stands under the variables the start values make, and is
    // entered with them, in order (`lang.md` 2.14).
    let made_by = push_starts(ctx, &mut starts);
    // The first values are moved into the states (`lang.md` 2.14): a token
    // the variable of a start value holds is the state's in the body, and
    // no request there takes it again. One whose value is a path is none
    // already, since the path is; this is one built of several.
    for local in &made_by {
        if ctx.local_of(*local).is_some_and(|local| local.tracked) {
            let var = ctx.add(Term::Free(*local), origin);
            crate::tokens::used(ctx, var, loc);
        }
    }
    let mark = ctx.changes_mark();
    // The tokens around the loop, and how many uses were noted, where the
    // body starts: what the body uses of them is what the loop captures.
    let unused = match tokens.all.is_empty() {
        true => crate::tokens::unused(ctx)?,
        false => Vec::new(),
    };
    let uses = ctx.token_uses_len();
    let made = assemble(ctx, &plan);
    // What the body leaves pending is what it changed from outside it.
    let changes = ctx.take_rebinds(mark);
    let (made, took) = made?;
    let captured: Vec<Leaving> = unused
        .into_iter()
        .filter(|token| {
            ctx.local_of(token.root)
                .is_some_and(|root| outer.keeps(root))
        })
        .filter(|token| {
            let fields = token.fields();
            ctx.token_uses()
                .iter()
                .skip(uses)
                .any(|used| used.covers(token.root, &fields))
        })
        .map(|token| Leaving {
            name: token.name(ctx),
            text: token.text.clone(),
            ty: token.ty,
            path: Some((token.root, token.steps.clone())),
            open: Vec::new(),
        })
        .collect();
    let mut entry = Vec::with_capacity(made_by.len());
    for local in &made_by {
        entry.push(ctx.add(Term::Free(*local), origin));
    }
    let entered = Entry {
        firsts: &entry,
        values: &first_values,
        starts: Some(made_by.as_slice()),
    };
    let (term, ty) = applied_fix(ctx, &plan, &made, &entered)?;
    let value_ty = match &plan.exit {
        Some(exit) => {
            let under_firsts = Env::empty().extend(ctx.cx().region(), first_values.iter().cloned());
            Some(ctx.eval_in(&under_firsts, exit.value)?)
        }
        None => None,
    };
    ctx.truncate(outer);
    let lets = starts
        .iter()
        .zip(&firsts)
        .zip(&made_by)
        .map(|((start, first), local)| LetBound {
            name: start.name,
            ty: start.ty_term,
            written: start.written,
            value: *first,
            local: *local,
        })
        .collect();
    let term = ctx.bind_lets(lets, term, origin)?;
    Ok(Pass {
        term,
        ty,
        value_ty,
        changes,
        captured,
        took,
        host_states,
    })
}

/// The loop, with a hidden state for each local from outside it that its
/// body changes (`lang.md` 2.14 "Writes"). The body is elaborated
/// once to find them, and again with them. A loop that is the whole value
/// of a statement gives the tuple of its value and of those, which the
/// statement binds; anywhere else it gives its value, and a read of what it
/// changed after it is refused.
fn loop_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    data: &LoopData,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>, bool)> {
    let outer = ctx.mark();
    let checkpoint = ctx.checkpoint();
    let opened = ctx.opened_roots_mark();
    let none = Hidden::default();
    let first = loop_pass(ctx, expr, data, expected, (&[], true), &none)?;
    outer_rebinds(ctx, data, outer)?;
    let mut written = written_names(ctx, data);
    // A field of a record from outside written in the body changes the
    // whole record, which the loop carries as it carries a local written
    // whole (`lang.md` 2.10 and 2.14).
    for root in ctx.opened_roots_since(opened) {
        let sym = ctx
            .local_of(root)
            .filter(|local| local.kind.binds() && outer.keeps(local))
            .and_then(|local| local.sym);
        if let Some(sym) = sym
            && !written.contains(&sym)
        {
            written.push(sym);
        }
    }
    // A loop that jumps to a loop outside it hands a `1` local from outside
    // on from turn to turn until the jump uses it, so each turn has it once
    // (`lang.md` 1.2 and 2.14).
    let mut used = Vec::new();
    if jumps_out(ctx, data, outer) {
        for sym in used_ones(ctx, data, outer)? {
            if !written.contains(&sym) {
                written.push(sym);
                used.push(sym);
            }
        }
    }
    let carried = carried_changes(ctx, outer, &written, &first.changes)?;
    // A loop in tail position of a branch or of another loop ends their
    // paths where it leaves: what those leave is asked there, of the
    // tokens this loop holds, and the loop gives nothing back itself.
    // So does a loop that jumps to a loop outside it: its exits give the
    // value of that loop.
    let leaves = exit_leaves(ctx, data.body);
    let passes_on = jumps_out(ctx, data, outer)
        || ctx.exit_frames().last().is_some_and(|frame| {
            (frame.meet.is_some() || frame.passes_on)
                && leaves.iter().any(|leaf| frame.leaves.contains(leaf))
        });
    // Anywhere else, a loop with an exit gives back the `Host` a state of
    // it carries, at the trace it started from, behind what it did, which
    // is a field of its value (`lang.md` 2.14, 4.2).
    // A value that takes a Host, the result of a body the loop ends, takes
    // the one the state carries: nothing is given back beside it.
    let value_takes = match expected {
        Some(ty) => holds_a_host(ctx, ty, 0)?,
        None => false,
    };
    let states_back = match !passes_on && !value_takes && has_exit(ctx, data) {
        true => first.host_states.clone(),
        false => Vec::new(),
    };
    if carried.is_empty() && first.captured.is_empty() && states_back.is_empty() {
        for rebind in first.changes {
            ctx.note_rebind(rebind);
        }
        return Ok((first.term, first.ty, false));
    }
    ctx.rewind(checkpoint);
    // A loop with an exit gives back each token it captured, unless the
    // value of the loop takes it; one with no exit gives nothing back,
    // since control never gets past it (`lang.md` 2.14). Which tokens the
    // value takes is seen at the exits, and the loop is then elaborated
    // again with that known.
    let count = first.captured.len();
    let mut tokens = Hidden {
        back: vec![!passes_on && has_exit(ctx, data); count],
        took: vec![None; count],
        all: first.captured,
        passes_on,
        states_back,
    };
    // A loop that jumps to a loop outside it stands in tail position of that
    // one, so nothing after it reads what it changed: its exits give the
    // value of the loop they jump to, and a jump stays a jump (`lang.md`
    // 2.14).
    let wraps = !jumps_out(ctx, data, outer);
    let made = loop {
        let again = ctx.checkpoint();
        let made = loop_pass(ctx, expr, data, expected, (&carried, wraps), &tokens)?;
        let mut known = true;
        for ((back, took), seen) in tokens
            .back
            .iter_mut()
            .zip(tokens.took.iter_mut())
            .zip(&made.took)
        {
            if *back && seen.is_some() {
                *back = false;
                *took = *seen;
                known = false;
            }
        }
        if known {
            break made;
        }
        ctx.rewind(again);
    };
    let value_ty = made.value_ty.ok_or(CoreError::BadId)?;
    let given_back = tokens.given_back();
    // A loop that gives nothing back gives its value alone.
    if carried.is_empty() && given_back.is_empty() {
        for rebind in made.changes {
            ctx.note_rebind(rebind);
        }
        return Ok((made.term, value_ty, false));
    }
    for rebind in made.changes {
        if !is_carried(&carried, &rebind) {
            ctx.note_rebind(rebind);
        }
    }
    let mut fields = Vec::with_capacity(carried.len());
    for one in &carried {
        fields.push(one.rebind());
    }
    if wraps && crate::block::front_made(ctx, expr, made.ty, fields) {
        return Ok((made.term, made.ty, true));
    }
    // Nothing else is left to leave. A loop in code that uses a token from
    // outside is bound in front of its statement (`lang.md` 2.7), and one in
    // tail position hands its tokens to the path around it, so none gives a
    // token back here. A loop that does not jump out carries only a local
    // its body writes whole, which is LUS4023 (`outer_rebinds`); one that
    // jumps out carries the `1` locals it hands on, which the loop it jumps
    // to carries too (`lang.md` 2.14).
    if !given_back.is_empty() || carried.iter().any(|one| !used.contains(&one.sym)) {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    Ok((made.term, value_ty, false))
}

/// A local from outside a loop that its body changes, which the loop
/// carries as a hidden state (`lang.md` 2.14 "Writes").
///
/// # Invariants
///
/// `sym` names a local that was in scope outside the loop, with no cell of its
/// own, and `ty` is its type where the loop stands.
#[derive(Clone, Debug)]
pub struct Carried<'r> {
    /// The local, by its name.
    pub(crate) sym: Symbol,
    /// The name its binder prints with.
    pub(crate) name: Name,
    /// Its type where the loop stands.
    pub(crate) ty: Value<'r>,
}

impl<'r> Carried<'r> {
    /// The change a tuple field of this carries, as a rebind to bind from
    /// that field.
    ///
    /// # Cost
    ///
    /// Constant time: it clones the type.
    pub(crate) fn rebind(&self) -> crate::changes::Rebind<'r> {
        crate::changes::Rebind {
            name: self.name,
            ty: self.ty,
            value: self.ty,
            branch: None,
            local: self.sym,
            from: None,
        }
    }
}

/// A loop being elaborated whose exits give its hidden states beside its
/// value (`lang.md` 2.14).
///
/// # Invariants
///
/// `carried`, `tokens`, `back` and `took` run in the order of the hidden states
/// of the loop; `back` and `took` have one entry for each token. A frame stays on
/// the stack of exit frames of the context while the loop or the branches it
/// stands for are elaborated.
#[derive(Clone)]
pub struct ExitFrame<'r> {
    /// Where the path was entered: a local the mark does not keep is the
    /// path's own. For a loop it stands before the loop's name and the
    /// fields of its fuel.
    mark: LocalsMark,
    /// The loop's name, for the frame of a loop.
    itself: Option<LocalId>,
    /// Whether its exits give the tuple of its value and of its states: a
    /// loop that jumps to a loop outside it gives that loop's value, and
    /// its states end with it.
    wraps: bool,
    /// The expressions in tail position of the body that leave the loop.
    leaves: Vec<ExprId>,
    /// The type of the value, under the states.
    result: Value<'r>,
    /// The type of the tuple, under the states.
    tuple: Value<'r>,
    /// The hidden states, in order.
    carried: Vec<Carried<'r>>,
    /// The tokens every path leaves: the ones a loop captures, which follow
    /// its hidden states, or the ones the branches of a `match` leave
    /// (`lang.md` 2.6 and 2.14).
    pub(crate) tokens: Vec<Leaving<'r>>,
    /// For each token, whether an exit gives it beside the value.
    pub(crate) back: Vec<bool>,
    /// For each token the value of the loop takes, an exit that was seen
    /// to.
    pub(crate) took: Vec<Option<Loc>>,
    /// Where the paths meet, among the places being elaborated.
    pub(crate) meet: Option<usize>,
    /// Whether it is the frame of a loop: a branch of a `match` has ends
    /// and no `self`.
    of_loop: bool,
    /// Whether it is the frame of a loop that passes its tokens on to the
    /// path around it, which asks at its exits what that path leaves.
    pub(crate) passes_on: bool,
}

/// How the paths of a frame end: the expressions in tail position, what
/// each gives, and what stands around it.
///
/// # Invariants
///
/// `result` is the type of the value alone and `tuple` the type of the value with
/// what leaves beside it; `leaves` are the expressions in tail position.
pub struct Ends<'r> {
    /// Whether each end gives a tuple around its value.
    pub wraps: bool,
    /// The expressions in tail position.
    pub leaves: Vec<ExprId>,
    /// The type of the value.
    pub result: Value<'r>,
    /// The type of the tuple.
    pub tuple: Value<'r>,
}

impl<'r> ExitFrame<'r> {
    /// Where the path was entered: a local the mark does not keep is the
    /// path's own.
    pub(crate) fn mark(&self) -> LocalsMark {
        self.mark
    }

    /// The frame of a branch of a `match` whose branches leave the same
    /// tokens (`lang.md` 2.6). `mark` is where the branch starts: a loop
    /// inside it has its name past that.
    ///
    /// # Cost
    ///
    /// Constant time: it moves what it is given.
    ///
    /// # Called by
    ///
    /// `crate::meets::enter_path`.
    pub(crate) fn of_path(
        mark: LocalsMark,
        ends: Ends<'r>,
        carried: Vec<Carried<'r>>,
        (tokens, back): (Vec<Leaving<'r>>, Vec<bool>),
        meet: usize,
    ) -> ExitFrame<'r> {
        ExitFrame {
            mark,
            itself: None,
            wraps: ends.wraps,
            leaves: ends.leaves,
            result: ends.result,
            tuple: ends.tuple,
            carried,
            tokens,
            back,
            took: Vec::new(),
            meet: Some(meet),
            of_loop: false,
            passes_on: false,
        }
    }

    /// Whether this frame, a path of the place `meet`, already ends at each
    /// of `leaves`. The branches after `else` of a binding with exits are
    /// ends of the block they stand in (`lang.md` 2.7), and each is a branch
    /// of the `match` the binding is too: entered as a path again it would
    /// give at its end what it leaves twice. It is one end.
    ///
    /// # Cost
    ///
    /// One scan of the frame's ends for each of `leaves`.
    ///
    /// # Called by
    ///
    /// `crate::meets::enter_path`.
    pub(crate) fn ends_at(&self, meet: usize, leaves: &[ExprId]) -> bool {
        !self.of_loop
            && self.meet == Some(meet)
            && leaves.iter().all(|leave| self.leaves.contains(leave))
    }
}

/// The changes a body left that its loop carries: an outer local it wrote.
///
/// # Cost
///
/// For each name written and each change, a scan of the carried locals so far and
/// one lookup of the local, so quadratic in their number; one `has_a_cell` check
/// for each local found.
///
/// # Called by
///
/// `crate::block::match_walk`.
pub(crate) fn carried_changes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    outer: LocalsMark,
    written: &[Symbol],
    changes: &[crate::changes::Rebind<'r>],
) -> Elab<'r, Vec<Carried<'r>>> {
    let mut carried: Vec<Carried> = Vec::new();
    let named = written.iter().copied();
    for sym in named.chain(changes.iter().map(|rebind| rebind.local)) {
        if carried.iter().any(|one| one.sym == sym) {
            continue;
        }
        let Some(local) = ctx.lookup_local(sym).and_then(|at| ctx.local(at)) else {
            continue;
        };
        if !local.kind.binds() || !outer.keeps(local) {
            continue;
        }
        // A write to a local with an address writes its cell (`lang.md`
        // 2.7), so the turns pass on the access, a token the loop captures,
        // and the name keeps reaching the cell.
        if crate::memory::has_a_cell(ctx, local.id) {
            continue;
        }
        let ty = local.ty;
        carried.push(Carried {
            sym,
            name: ctx.name(sym),
            ty,
        });
    }
    Ok(carried)
}

/// The names a loop body writes whole, `mut x = e;` (`lang.md` 2.7): a
/// write in a branch leaves no change to find after it. A state of the loop
/// hides the local of its name, and a lambda or a function changes no local
/// from outside it (`lang.md` 2.5).
fn written_names<'r>(ctx: &Ctx<'_, 'r>, data: &LoopData) -> Vec<Symbol> {
    let Some(ast) = ctx.ast() else {
        return Vec::new();
    };
    let states: Vec<Symbol> = ast
        .loop_states(data.states)
        .iter()
        .map(|state| state.name.sym)
        .collect();
    let mut found = Vec::new();
    let mut todo = vec![NodeId::Expr(data.body)];
    while let Some(node) = todo.pop() {
        match node {
            NodeId::Stmt(stmt) => {
                if let Stmt::Write { target, .. } = *ast.stmt(stmt)
                    && let Expr::Name(name) = *ast.expr(target)
                    && !found.contains(&name.sym)
                    && !states.contains(&name.sym)
                {
                    found.push(name.sym);
                }
            }
            NodeId::Expr(expr) => {
                if matches!(ast.expr(expr), Expr::Lambda { .. } | Expr::Function(_)) {
                    continue;
                }
            }
            _ => {}
        }
        todo.extend(ast.children(node));
    }
    found
}

/// LUS4023 at the first write in a loop body to a local from outside it
/// that has no address: a rebinding that the next turn would not see. What
/// changes from turn to turn is a state, and what the loop computes leaves
/// in its value (`lang.md` 2.14 "Writes"). A write through an address, and
/// one to a local with an address, change an access, which is a state of
/// its own; a write to a constant is the error of 2.15.
fn outer_rebinds<'r>(ctx: &mut Ctx<'_, 'r>, data: &LoopData, outer: LocalsMark) -> Elab<'r, ()> {
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let states: Vec<Symbol> = ast
        .loop_states(data.states)
        .iter()
        .map(|state| state.name.sym)
        .collect();
    let mut targets = Vec::new();
    let mut todo = vec![NodeId::Expr(data.body)];
    while let Some(node) = todo.pop() {
        match node {
            NodeId::Stmt(stmt) => {
                if let Stmt::Write { target, .. } = *ast.stmt(stmt) {
                    targets.push(target);
                }
            }
            NodeId::Expr(expr) => {
                if matches!(ast.expr(expr), Expr::Lambda { .. } | Expr::Function(_)) {
                    continue;
                }
            }
            _ => {}
        }
        todo.extend(ast.children(node));
    }
    targets.sort_by_key(|target| ctx.expr_loc(*target).span.start);
    for target in targets {
        let mut root = target;
        while let Expr::Path { base, .. } | Expr::Index { base, .. } = ctx.expr(root) {
            root = base;
        }
        let Expr::Name(name) = ctx.expr(root) else {
            continue;
        };
        if states.contains(&name.sym) {
            continue;
        }
        let Some(local) = ctx.lookup_local(name.sym).and_then(|at| ctx.local(at)) else {
            continue;
        };
        if !local.kind.binds() || !outer.keeps(local) || local.constant.is_some() || local.key {
            continue;
        }
        let (id, ty) = (local.id, local.ty);
        // A path from an address writes through it; the address itself,
        // written whole, is rebound as any other local is.
        let through = root != target && crate::memory::pointee(ctx, &ty)?.is_some();
        if crate::memory::has_a_cell(ctx, id) || through {
            continue;
        }
        let text = ctx.text(name.sym).to_string();
        let loc = ctx.expr_loc(target);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::TOKENS_DIFFER_WHERE_PATHS_MEET,
                loc,
                format!(
                    "`{text}` is a local from outside the loop, with no address: this write is a rebinding that the next turn would not see: carry it as a state"
                ),
            )
            .with_data("local", Data::str(text))
            .with_data("fix", Data::str("carry it as a state")),
        ));
    }
    Ok(())
}

/// The locals of class `1` from outside a loop that its body names: a
/// state of the loop hides the local of its name, and a lambda or a
/// function names no runtime local from outside it (`lang.md` 2.5).
fn used_ones<'r>(ctx: &Ctx<'_, 'r>, data: &LoopData, outer: LocalsMark) -> Elab<'r, Vec<Symbol>> {
    let Some(ast) = ctx.ast() else {
        return Ok(Vec::new());
    };
    let states: Vec<Symbol> = ast
        .loop_states(data.states)
        .iter()
        .map(|state| state.name.sym)
        .collect();
    let mut named = Vec::new();
    let mut todo = vec![NodeId::Expr(data.body)];
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node {
            match ast.expr(expr) {
                Expr::Lambda { .. } | Expr::Function(_) => continue,
                Expr::Name(name) if !named.contains(&name.sym) && !states.contains(&name.sym) => {
                    named.push(name.sym);
                }
                _ => {}
            }
        }
        todo.extend(ast.children(node));
    }
    let mut found = Vec::new();
    for sym in named {
        let Some(local) = ctx.lookup_local(sym).and_then(|at| ctx.local(at)) else {
            continue;
        };
        if !local.kind.binds() || !outer.keeps(local) || local.mark == Some(Mark::Erased) {
            continue;
        }
        let ty = local.ty;
        if crate::roles::class_here(ctx, &ty)? == Class4::One {
            found.push(sym);
        }
    }
    Ok(found)
}

/// Whether a change is one of the hidden states.
///
/// # Called by
///
/// `crate::block::in_front`.
pub(crate) fn is_carried<'r>(carried: &[Carried<'r>], rebind: &crate::changes::Rebind<'r>) -> bool {
    carried.iter().any(|one| one.sym == rebind.local)
}

/// A hidden state as it stands here: the local of its name.
///
/// # Cost
///
/// One lookup, one `read_whole` of a record that has fields rebound, and one
/// `check_against` of the local's type with the type of the state.
///
/// # Called by
///
/// [`exit_tuple`], [`call_of_self`], [`loop_pass`], `crate::block::branch_tuple`.
pub(crate) fn carried_now<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Carried<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let at = ctx.lookup_local(one.sym).ok_or(CoreError::BadId)?;
    let (id, ty) = ctx
        .local(at)
        .map(|local| (local.id, local.ty))
        .ok_or(CoreError::BadId)?;
    // A record with a field rebound is its fields as they are now
    // (`lang.md` 2.10).
    let (term, found) = match crate::opened::read_whole(ctx, origin, id, None)? {
        Some(found) => found,
        None => (ctx.local_use(at, origin)?.0, ty),
    };
    // A write may have changed the type of the local (`lang.md` 2.7): every
    // path leaves it with the type its field has.
    crate::expr::check_against(ctx, term, &found, &one.ty, origin)
}

/// The tuple type of a loop with hidden states: its result, then each
/// state. Written under the state binders.
///
/// # Cost
///
/// Quotes the type of the value, of every hidden state and of every token that
/// leaves, each once, closes each over the fields before it, and builds one
/// telescope: linear in the number of states and tokens, times the size of
/// their types.
///
/// # Called by
///
/// [`loop_pass`], `crate::block::made_type`, `crate::block::in_front`,
/// `crate::block::branch_tuple`.
pub(crate) fn carried_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value_ty: TermId,
    carried: &[Carried<'r>],
    tokens: &[Leaving<'r>],
    origin: Origin,
) -> Elab<'r, TermId> {
    let mark = ctx.mark();
    let first = ctx.eval(value_ty)?;
    let mut binders = vec![Binder::new(ctx.no_name(), value_ty, Written::None, false)];
    // The local of each field, which the fields after it are closed over.
    let mut fields = vec![ctx.push_bound(None, crate::content::HIDDEN, first, None)];
    let mut made = Ok(());
    for one in carried {
        match ctx.quote(&one.ty) {
            Ok(ty) => {
                binders.push(Binder::new(one.name, ty, Written::None, false));
                fields.push(ctx.push_bound(None, one.name, one.ty, None));
            }
            Err(error) => {
                made = Err(error);
                break;
            }
        }
    }
    // Then each token that leaves, as a field held `tracked`, after the
    // contents its type reads from the tuple, which are erased fields
    // (`lang.md` 2.6).
    for one in tokens {
        if made.is_err() {
            break;
        }
        let mut contents = Vec::with_capacity(one.open.len());
        for open in &one.open {
            match ctx.quote(&open.ty) {
                Ok(ty) => {
                    binders.push(Binder::new(open.name, ty, Written::Ghost, false));
                    let local = ctx.push_bound(None, open.name, open.ty, Some(Mark::Erased));
                    fields.push(local);
                    contents.push(Value::free(local));
                }
                Err(error) => {
                    made = Err(error);
                    break;
                }
            }
        }
        if made.is_err() {
            break;
        }
        let field = match one.with_contents(ctx, &contents) {
            Ok(field) => field,
            Err(error) => {
                made = Err(error);
                break;
            }
        };
        match ctx.quote(&field).and_then(|ty| Ok((ty, one.written(ctx)?))) {
            Ok((ty, written)) => {
                binders.push(Binder::new(one.name, ty, written, false));
                fields.push(ctx.push_bound(None, one.name, field, None));
            }
            Err(error) => made = Err(error),
        }
    }
    ctx.truncate(mark);
    made?;
    let binders = ctx.close_telescope(&binders, &fields)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::TupleTy(telescope, None), origin))
}

/// The expressions in tail position of a loop body that leave the loop
/// (`lang.md` 2.14 "Tail position"): through a block, the branches of a
/// `match`, the `else` of a binding with exits, and a loop in tail
/// position. A block with no value is one itself.
///
/// # Cost
///
/// Walks the tail of the body, through blocks, `match` branches and loops in tail
/// position, once; it does not read the other statements.
///
/// # Called by
///
/// [`loop_pass`], [`jumps_out`], `crate::meets::enter_path`.
pub(crate) fn exit_leaves<'r>(ctx: &Ctx<'_, 'r>, body: ExprId) -> Vec<ExprId> {
    tail_of(ctx, body).0
}

/// The same leaves, and the labels of the loops in tail position that the
/// walk went into.
fn tail_of<'r>(ctx: &Ctx<'_, 'r>, body: ExprId) -> (Vec<ExprId>, Vec<Symbol>) {
    let mut leaves = Vec::new();
    let mut labels = Vec::new();
    let mut todo = vec![body];
    while let Some(expr) = todo.pop() {
        match ctx.expr(expr) {
            Expr::Loop(id) => {
                if let Some(inner) = ctx.ast().and_then(|ast| ast.loop_data(id)) {
                    labels.extend(inner.label.iter().map(|label| label.sym));
                    todo.push(inner.body);
                }
            }
            Expr::Block { tail, .. } => {
                if tail.is_none() {
                    leaves.push(expr);
                }
                todo.extend(exit_leaves_step(ctx, expr));
            }
            Expr::Match { .. } => todo.extend(exit_leaves_step(ctx, expr)),
            _ => leaves.push(expr),
        }
    }
    (leaves, labels)
}

/// A value in tail position of a loop with hidden states leaves the loop
/// beside them: the tuple of that value and of each as it stands there
/// (`lang.md` 2.14). A call of a loop's name is a turn, not an exit, and a
/// block is left to its own statements. The same holds of a branch of a
/// `match` whose branches leave tokens (`lang.md` 2.6). `expected` is what
/// the place asks, which is the type of the value where no tuple is given.
///
/// # Cost
///
/// For an expression in tail position of a loop with hidden states, one
/// [`befores`] over the frames it leaves, one `check` of the expression (the one
/// check the caller would have made), and one [`ends`], which for each frame
/// builds the exit tuple: a [`carried_now`] for each hidden state and one `quote`
/// of the whole tuple type. So every exit of a loop quotes the tuple type of its
/// states again, and a loop with `e` exits and `s` states costs `e` times `s`
/// reads of locals. An expression that is no exit returns after a scan of the
/// frames.
///
/// # Called by
///
/// `crate::expr::check`, `crate::block::tail_value`.
pub fn exit_leaf<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    if matches!(ctx.expr(expr), Expr::Block { .. }) {
        return Ok(None);
    }
    // A loop in tail position of another leaves both with the same value, so
    // an expression in tail position of both leaves each, the inner tuple
    // around the outer one. A call of a loop's name is a turn of that loop:
    // it leaves only the loops inside it, with the value that loop gives
    // (`lang.md` 2.14).
    let callee = called_loop(ctx, expr);
    let frames = leaf_frames(ctx, expr, callee);
    let meets = callee.is_none() && frames.iter().any(|frame| frame.meet.is_some());
    let outermost = frames.iter().rev().find(|frame| frame.wraps);
    if outermost.is_none() && !meets {
        return Ok(None);
    }
    let result = outermost.map_or(*expected, |frame| frame.result);
    let before = befores(ctx, &frames, meets)?;
    let kept = ctx.exit_frames().len().saturating_sub(frames.len());
    let popped = ctx.exit_frames().split_off(kept);
    let made = match meets {
        // The end of a path is the last expression of a block.
        true => crate::block::tail_value(ctx, expr, &result),
        false => check(ctx, expr, &result),
    };
    ctx.exit_frames().extend(popped);
    let value = made?;
    let origin = ctx.origin_of_expr(expr);
    // A path that gives an `Exited` never gets to its end: it is asked
    // nothing, and gives the tuple of the innermost frame that wraps
    // (`lang.md` 2.6).
    let stated = frames
        .iter()
        .find(|frame| frame.wraps)
        .map_or(&result, |frame| &frame.tuple);
    if let Some(stopped) = crate::block::exited_end(ctx, value, &result, stated, origin)? {
        return Ok(Some(stopped));
    }
    Ok(Some(ends(ctx, &frames, &before, meets, value, origin)?))
}

/// A block with no value in tail position of a loop with hidden states: its
/// `Unit` leaves the loop beside them, as they stand after its statements.
///
/// # Cost
///
/// As [`exit_leaf`] for a block with no value: one [`befores`], the closure that
/// makes the block's `Unit`, and one [`ends`].
///
/// # Called by
///
/// `crate::block::statements_in_scope`.
pub fn exit_no_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    expected: &Value<'r>,
    no_value: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, TermId>,
) -> Elab<'r, Option<TermId>> {
    let frames = leaf_frames(ctx, block, None);
    let meets = frames.iter().any(|frame| frame.meet.is_some());
    let outermost = frames.iter().rev().find(|frame| frame.wraps);
    if outermost.is_none() && !meets {
        return Ok(None);
    }
    let result = outermost.map_or(*expected, |frame| frame.result);
    let before = befores(ctx, &frames, meets)?;
    let value = no_value(ctx, &result)?;
    let origin = ctx.origin_of_expr(block);
    Ok(Some(ends(ctx, &frames, &before, meets, value, origin)?))
}

/// What each frame an end leaves holds before the value is made.
fn befores<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frames: &[ExitFrame<'r>],
    meets: bool,
) -> Elab<'r, Vec<Vec<bool>>> {
    let mut before = Vec::with_capacity(frames.len());
    for frame in frames {
        before.push(match meets {
            true => meets::before_value(ctx, frame)?,
            false => Vec::new(),
        });
    }
    Ok(before)
}

/// The end of a path once its value is made: each frame it leaves, from
/// the outermost, is given what that frame's paths leave, in a tuple around
/// the value where the frame gives one.
fn ends<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frames: &[ExitFrame<'r>],
    before: &[Vec<bool>],
    meets: bool,
    value: TermId,
    origin: Origin,
) -> Elab<'r, TermId> {
    // The value is made first, and what it asks is found before the tokens
    // that leave beside it are (`lang.md` 2.14).
    if meets {
        let floor = ctx.request_floor();
        crate::tokens::settle_statement(ctx, floor)?;
    }
    // What each frame holds once the value is made, before a frame around
    // takes what its paths leave.
    let made = befores(ctx, frames, meets)?;
    // A value that never returns leaves nothing, and one that holds no
    // token used up the tokens it took (`lang.md` 2.14).
    let holds = !meets || never_returns(ctx, value) || meets::may_hold(ctx, value)?;
    let mut value = value;
    for ((frame, before), made) in frames.iter().zip(before).zip(&made).rev() {
        let tokens = match meets {
            true => meets::after_value(ctx, frame, (before, made), holds, origin)?,
            false => Vec::new(),
        };
        if frame.wraps {
            value = exit_tuple(ctx, frame, value, &tokens, origin)?;
        }
    }
    Ok(value)
}

/// Whether a value never returns: a `match` with no branch, under the
/// bindings in front of it (`lang.md` 2.6).
fn never_returns<'r>(ctx: &Ctx<'_, 'r>, value: TermId) -> bool {
    let store = ctx.cx().store();
    let mut at = value;
    for _ in 0..lus_core::error::MAX_DEPTH {
        match store.term(at) {
            Some(Term::Let(id)) => match store.let_data(id) {
                Some(data) => at = data.body,
                None => return false,
            },
            Some(Term::Match(id)) => {
                return store
                    .match_data(id)
                    .is_some_and(|data| data.branches.is_empty() && data.default.is_none());
            }
            _ => return false,
        }
    }
    false
}

/// The loops with hidden states the expression leaves, innermost first: each
/// loop in tail position of the one outside it. A call of a loop's name
/// leaves only the loops inside that one.
///
/// The branches of one `match` meet once: where an end of a block is also
/// the body of a branch after `else` in it, the frame of that branch and the
/// frame of the block are paths of one `match` (`lang.md` 2.7), and the end
/// leaves it once, by the innermost.
fn leaf_frames<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: Option<LocalId>,
) -> Vec<ExitFrame<'r>> {
    let mut met: Vec<usize> = Vec::new();
    // A frame inside the loop called is entered after its name.
    let callee = callee.map(|id| ctx.local_of(id).cloned());
    ctx.exit_frames()
        .iter()
        .rev()
        .take_while(|frame| frame.leaves.contains(&expr))
        .take_while(|frame| {
            callee
                .as_ref()
                .is_none_or(|local| local.as_ref().is_some_and(|local| frame.mark.keeps(local)))
        })
        .filter(|frame| match frame.meet {
            Some(at) if met.contains(&at) => false,
            Some(at) => {
                met.push(at);
                true
            }
            None => true,
        })
        .cloned()
        .collect()
}

/// The tuple an exit leaves a loop with.
fn exit_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frame: &ExitFrame<'r>,
    value: TermId,
    tokens: &[TermId],
    origin: Origin,
) -> Elab<'r, TermId> {
    let mut rest = Vec::with_capacity(frame.carried.len() + tokens.len());
    for one in &frame.carried {
        rest.push(carried_now(ctx, one, origin)?);
    }
    rest.extend_from_slice(tokens);
    let ty = ctx.quote(&frame.tuple)?;
    value_first(ctx, (ty, &frame.result), value, &rest, origin)
}

/// The tuple of a value and of what a block, a branch or a loop left
/// beside it. A value that runs is bound first to a hidden local and the
/// tuple holds that local: a field of class `*` may be copied, and the
/// value, which may use a `1` local, runs once (`lang.md` 1.2 and 2.7).
///
/// # Cost
///
/// When the value is a local, one tuple. Otherwise one `quote` of its type, one
/// tuple and one `Let`.
///
/// # Called by
///
/// [`exit_tuple`], `crate::block::tupled`, `crate::block::branch_tuple`.
pub(crate) fn value_first<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (tuple_ty, value_ty): (TermId, &Value<'r>),
    value: TermId,
    rest: &[TermId],
    origin: Origin,
) -> Elab<'r, TermId> {
    if matches!(ctx.cx().store().term(value), Some(Term::Free(_))) {
        let mut terms = Vec::with_capacity(rest.len() + 1);
        terms.push(value);
        terms.extend_from_slice(rest);
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        return Ok(ctx.add(Term::Tuple(tuple_ty, range), origin));
    }
    // The other fields and the type move under the local as they are
    // written: quoting them again would write each local a binding defines
    // as its definition, which would then run where the program reads the
    // local. They name the locals of the scope by name, so the binder of the
    // hidden local moves none of them.
    let ty = ctx.quote(value_ty)?;
    let mut terms = Vec::with_capacity(rest.len() + 1);
    terms.push(ctx.add(Term::Var(lus_core::ids::Ix(0)), origin));
    terms.extend_from_slice(rest);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let body = ctx.add(Term::Tuple(tuple_ty, range), origin);
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: crate::content::HIDDEN,
        ty,
        written: Written::None,
        value,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// Whether an expression in tail position of this one leaves a loop: it
/// calls a loop's name, or it is an exit of the innermost loop with hidden
/// states. Such an expression is the loop's own value or turn, and a tuple
/// around it would make a jump a call (`lang.md` 2.14).
///
/// # Cost
///
/// Clones the leaves of the innermost frame, then walks the tail of `expr` once,
/// with one [`called_loop`] for each call it meets.
///
/// # Called by
///
/// `crate::block::in_front`.
pub(crate) fn leaves_a_loop<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    let exits = ctx
        .exit_frames()
        .last()
        .map(|frame| frame.leaves.clone())
        .unwrap_or_default();
    if exits.contains(&expr) {
        return true;
    }
    // Inside a loop written in the expression, `self` names that loop, and
    // only a label names one outside it.
    let mut todo = vec![(expr, false)];
    while let Some((at, inner)) = todo.pop() {
        if matches!(ctx.expr(at), Expr::Block { .. } | Expr::Match { .. }) {
            todo.extend(
                exit_leaves_step(ctx, at)
                    .into_iter()
                    .map(|one| (one, inner)),
            );
            continue;
        }
        if let Expr::Loop(id) = ctx.expr(at) {
            if let Some(data) = ctx.ast().and_then(|ast| ast.loop_data(id)) {
                todo.push((data.body, true));
            }
            continue;
        }
        if exits.contains(&at) {
            return true;
        }
        let Expr::Call { head, .. } = ctx.expr(at) else {
            continue;
        };
        let named = matches!(ctx.expr(head), Expr::Name(_));
        if (named || !inner) && called_loop(ctx, at).is_some() {
            return true;
        }
    }
    false
}

/// The expressions one step down in tail position of a block or a `match`:
/// the bodies of the `else` of a binding with exits and the tail of a block,
/// the bodies of the branches of a `match`.
fn exit_leaves_step<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Vec<ExprId> {
    let mut found = Vec::new();
    match ctx.expr(expr) {
        Expr::Block { stmts, tail } => {
            for stmt in ctx.stmt_list(stmts) {
                if let Stmt::Let {
                    exits: Some(exits), ..
                } = ctx.stmt(stmt)
                {
                    found.extend(ctx.ast().map_or(Vec::new(), |ast| {
                        ast.branches(exits).iter().map(|one| one.body).collect()
                    }));
                }
            }
            found.extend(tail);
        }
        Expr::Match { branches, .. } => {
            found.extend(ctx.ast().map_or(Vec::new(), |ast| {
                ast.branches(branches).iter().map(|one| one.body).collect()
            }));
        }
        _ => {}
    }
    found
}

/// Whether an exit of the loop's body calls the name of a loop outside it.
fn jumps_out<'r>(ctx: &Ctx<'_, 'r>, data: &LoopData, outer: LocalsMark) -> bool {
    let own = data.label.map(|label| label.sym);
    exit_leaves(ctx, data.body).into_iter().any(|leaf| {
        let Expr::Call { head, .. } = ctx.expr(leaf) else {
            return false;
        };
        let Expr::Name(written) = ctx.expr(head) else {
            return false;
        };
        Some(written.sym) != own
            && called_loop(ctx, leaf)
                .and_then(|name| ctx.local_of(name))
                .is_some_and(|name| outer.keeps(name))
    })
}

/// The name of the loop the expression calls: `self` or a label.
///
/// # Cost
///
/// Constant time: one lookup of a name.
///
/// # Called by
///
/// [`exit_leaf`], [`jumps_out`], [`has_exit`], [`leaves_a_loop`].
pub(crate) fn called_loop<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<LocalId> {
    let Expr::Call { head, .. } = ctx.expr(expr) else {
        return None;
    };
    let found = match ctx.expr(head) {
        Expr::Name(written) => ctx.lookup_local(written.sym),
        Expr::SelfFn => ctx.lookup_self(),
        _ => None,
    };
    found
        .and_then(|at| ctx.local(at))
        .filter(|local| matches!(local.kind, LocalKind::SelfLoop(_)))
        .map(|local| local.id)
}

/// Whether a type holds a `Host`: is one, or holds one in a field of a
/// tuple or in an argument of a type (`lang.md` 4.2).
///
/// # Cost
///
/// One force of the type and of each part read, down to a depth of 64.
///
/// # Called by
///
/// [`loop_term`].
fn holds_a_host<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, rec: u32) -> Elab<'r, bool> {
    if rec >= 64 {
        return Ok(false);
    }
    let host = ctx.cx().signature().builtins().global(Known::EffectsHost);
    match ctx.force(ty)? {
        Value::Rigid(lus_core::value::Head::Global(global), _) if Some(global) == host => Ok(true),
        Value::TypeCon(_, args) => {
            for arg in args.iter() {
                if holds_a_host(ctx, arg, rec + 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::TupleTy(closure, _) => {
            let binders = ctx
                .cx()
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let mut env = closure.env;
            for binder in &binders {
                let field = ctx.eval_in(&env, binder.ty)?;
                if holds_a_host(ctx, &field, rec + 1)? {
                    return Ok(true);
                }
                env = env.push(ctx.cx().region(), Value::var(Lvl(env.len())));
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// The hidden states of the loop of that name, and the tokens it captures.
/// The `Host` a written state carries is given back at the exits only: the
/// state itself carries it to the next turn.
fn hidden_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: LocalId,
) -> Option<(Vec<Carried<'r>>, Vec<Leaving<'r>>)> {
    ctx.exit_frames()
        .iter()
        .rev()
        .find(|frame| frame.of_loop && frame.itself == Some(name))
        .map(|frame| {
            let captured = frame
                .tokens
                .iter()
                .filter(|token| token.open.iter().all(|open| open.trace.is_none()))
                .cloned()
                .collect();
            (frame.carried.clone(), captured)
        })
}

/// Whether a path through the body of a loop leaves it with a value: an
/// expression in tail position that is no call of a loop's name. A loop
/// with none never lets control past it (`lang.md` 2.14).
fn has_exit<'r>(ctx: &Ctx<'_, 'r>, data: &LoopData) -> bool {
    // A loop in tail position leaves this one where it leaves, and its own
    // name is called inside it.
    let (leaves, mut labels) = tail_of(ctx, data.body);
    labels.extend(data.label.iter().map(|label| label.sym));
    leaves.into_iter().any(|leaf| {
        let Expr::Call { head, .. } = ctx.expr(leaf) else {
            return true;
        };
        match ctx.expr(head) {
            Expr::SelfFn => false,
            Expr::Name(written) => {
                !labels.contains(&written.sym) && called_loop(ctx, leaf).is_none()
            }
            _ => true,
        }
    })
}

/// The type of a start value with the states before it as variables and not
/// as the values they start at, written where the caller stands, with the
/// states in scope. The start value was elaborated under the variables the
/// start values make, and `as_states` reads each of those as the state at
/// its place. Nothing when the core cannot type the term yet, as when an
/// unknown in it is not solved; the type as it stands at the start values is
/// then the one the state takes.
fn type_under_states<'r>(
    ctx: &mut Ctx<'_, 'r>,
    first: TermId,
    as_states: &[ScopeArg],
) -> Option<TermId> {
    let term = lus_core::zonk::zonk(ctx.cx_mut(), Lvl(0), first).ok()?;
    let term = lus_core::abstraction::substitute_locals(ctx.cx_mut(), term, as_states).ok()?;
    let ty = ctx.type_of(term).ok()?;
    ctx.quote(&ty).ok()
}

/// The variable one start value makes: the states after it see it in their
/// start values, and the `Fix` is entered with it (`lang.md` 2.14).
struct Start<'r> {
    /// The name of the state, when the source wrote one.
    sym: Option<Symbol>,
    /// How the variable is written: a hidden state for a cell is erased.
    written: Written,
    /// The same, for printing.
    name: Name,
    /// Its type, under the start values before it.
    ty: Value<'r>,
    /// The same, written under those variables.
    ty_term: TermId,
    /// The start value.
    value: Value<'r>,
    /// The local of the variable, once it was brought into scope. Each time
    /// it is brought back it is the same local, so a start value written
    /// over it, and an unknown made while it was in scope, name the binding
    /// that is made of it at the end.
    local: Option<LocalId>,
}

/// Brings the variables of the start values into scope, in order, and
/// gives their locals.
fn push_starts<'r>(ctx: &mut Ctx<'_, 'r>, starts: &mut [Start<'r>]) -> Vec<LocalId> {
    let mut locals = Vec::with_capacity(starts.len());
    for start in starts {
        let local = match start.local {
            Some(id) => ctx.push_defined_again(id, start.sym, start.name, start.ty, start.value),
            None => ctx.push_defined(start.sym, start.name, start.ty, start.value),
        };
        start.local = Some(local);
        locals.push(local);
    }
    locals
}

/// A `function` that calls itself and that the structural check refused,
/// with the fuel the checker makes (`lang.md` 2.14): the declared function,
/// with its own binders, around the call of an inner `Fix` that takes one
/// more binder, the fuel, entered with `wf_nat()`. A caller sees the declared
/// parameters only. A local function keeps its own `Fix`, which the call of
/// the inner one is the whole body of; the function a definition is keeps
/// its `Lam`, whose self name the inner `Fix` stands for.
///
/// # Cost
///
/// As [`function_with_fuel_named`].
///
/// # Called by
///
/// `crate::function::infer_function_of_class`.
pub fn function_with_fuel<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    local: bool,
    class: PiClass,
) -> Elab<'r, (TermId, Value<'r>)> {
    function_with_fuel_named(ctx, expr, id, local, class, None)
}

/// The same, for a function that a forward declaration named: inside its own
/// cycle that name is read as the self name (`lang.md` 2.2), so a call by it
/// is a call of the function with the fuel. A label, when there is one, is
/// a name a call uses as well.
///
/// # Cost
///
/// Reads the signature once and evaluates the function type, then elaborates the
/// body once, inside [`fuelled_body`], after one [`crate::measure_search::begin`]
/// for the measure. This is the second elaboration of the function (the first
/// was refused by the structural check), so a function that needs fuel costs its
/// body at least twice. The binders are opened twice more, each time evaluating
/// and quoting every type ([`open_binders`], quadratic in their number).
///
/// # Called by
///
/// [`function_with_fuel`], `crate::top::elaborate_value`.
pub fn function_with_fuel_named<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    local: bool,
    class: PiClass,
    forward: Option<Symbol>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let loc = ctx.expr_loc(expr);
    let signature = function::signature_of_class(ctx, expr, id, class)?;
    let outer = signature.outer;
    // The function type stands outside the binders, so they go away while it
    // is read.
    ctx.truncate(outer);
    let pi = ctx.eval(signature.pi)?;
    // `function.rs` asks for a fuel only for a function with a body.
    if data.body.is_none() {
        return Err(ElabError::Core(CoreError::BadId));
    }
    if !local {
        declare_signature(ctx, signature.pi)?;
    }
    // The body is a function's body, wherever the checker reads it: what
    // runs in it runs, and nothing in it stands at the top level
    // (`lang.md` 2.2 and 2.15), as `function.rs` reads a body with no fuel.
    let ran = ctx.set_body_runs(signature.runs);
    let checker_runs = data.result.is_some_and(|result| {
        ctx.ast()
            .is_some_and(|ast| function::under_const(ast, result).is_some())
    });
    let checker_ran = ctx.set_checker_body(checker_runs || ctx.checker_body());
    let around = ctx.enter_body(signature.tracked);
    let made = fuelled_body(
        ctx,
        (expr, origin, loc),
        &data,
        &signature,
        (local, forward),
        pi,
    );
    ctx.leave_body(around);
    ctx.set_body_runs(ran);
    ctx.set_checker_body(checker_ran);
    made
}

/// The rest of [`function_with_fuel_named`], inside the body.
fn fuelled_body<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, origin, loc): (ExprId, Origin, Loc),
    data: &lus_syntax::ast::FunctionData,
    signature: &function::FunctionSignature<'r>,
    (local, forward): (bool, Option<Symbol>),
    pi: Value<'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let outer = signature.outer;
    let Some(body) = data.body else {
        return Err(ElabError::Core(CoreError::BadId));
    };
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
            captured: false,
            binder: *binder,
        });
    }

    // The measure stands with the declared binders in scope, as the result
    // does, and is closed over them as the result is.
    let self_sym = data.label.map(|name| name.sym).or(forward);
    let also = forward.filter(|name| Some(*name) != self_sym);
    let parameters: Vec<LocalId> = signature.locals.iter().map(|local| local.id).collect();
    function::open_signature(ctx, signature);
    let head = Head {
        self_names: self_sym.into_iter().chain(also).collect(),
        states: declared.iter().filter_map(|one| one.sym).collect(),
        body,
    };
    let measure = measure_search::begin(ctx, expr, &head, origin)
        .and_then(|(built, search)| Ok((close_built(ctx, built, &parameters)?, search)));
    ctx.truncate(outer);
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
        forward: also,
        kind: FixKind::Function,
        declared,
        result: signature.result,
        fuel: Some(built),
        search: Some(search),
        unbounded: false,
        body,
        exit: None,
    };

    // The declared function takes the declared binders and hands them to the
    // `Fix` with the first fuel (`lang.md` 2.14).
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let (_, mut over, values) = open_binders(ctx, &plan.declared)?;
        // A local function stays a `Fix` of its own, whose body stands under
        // its binders and then its name. The name is never called: every call
        // of the body goes to the inner `Fix`.
        if local {
            over.push(ctx.push_bound(None, name, pi, None));
        }
        let mut firsts = Vec::with_capacity(values.len());
        for value in &values {
            firsts.push(ctx.quote(value)?);
        }
        // The inner `Fix` stands under the binders of the declared function.
        // They are handed to it, so its body is a function body of its own
        // that captures none of them (`lang.md` 2.5 and 2.14): a token of
        // the declared function is reached through the `Fix`'s binder only.
        let around = ctx.enter_body(signature.tracked);
        let made = assemble(ctx, &plan);
        ctx.leave_body(around);
        let (made, _) = made?;
        let entered = Entry {
            firsts: &firsts,
            values: &values,
            starts: None,
        };
        let (call, _) = applied_fix(ctx, &plan, &made, &entered)?;
        let call = ctx.close_over(call, &over)?;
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
    ctx.truncate(outer);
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
fn declare_signature<'r>(ctx: &mut Ctx<'_, 'r>, pi: TermId) -> Elab<'r, ()> {
    let Some(definition) = ctx.definition().copied() else {
        return Ok(());
    };
    if definition.global.is_some() || ctx.global_of_item(definition.item).is_some() {
        return Ok(());
    }
    if has_unsolved_meta(ctx.cx(), pi).is_some() {
        return Ok(());
    }
    let pi = zonk(ctx.cx_mut(), Lvl(0), pi)?;
    let global = ctx.declare_item(definition.item, definition.name, pi, GlobalKind::Def);
    ctx.set_definition_global(global);
    Ok(())
}

/// A call whose callee is the name of an enclosing `loop`, or the self name of
/// a function whose fuel the checker makes: the state, and the fuel of the
/// next turn, which the checker owes (`lang.md` 2.14).
///
/// # Cost
///
/// One [`call::match_entries`] over the state binders of the loop (see its cost),
/// one [`carried_now`] for each hidden state, one `at_self` for each token, and
/// one `next_fuel` for the fuel, which evaluates the measure at the new arguments;
/// for a function, one `unchanged` check that evaluates the type of each binder
/// under the values before it, quadratic in the binders. The step arguments and
/// the types are read again at every `self` in the body, so a body with `k`
/// turns pays this `k` times.
///
/// # Called by
///
/// `crate::call::call`.
pub fn call_of_self<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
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
    // The hidden states follow the written ones, and a call gives each the
    // value it has where the call stands (`lang.md` 2.14 "Writes").
    let (hidden, tokens) = hidden_of(ctx, local.id).unwrap_or_default();
    let shown = state.len().saturating_sub(hidden.len() + tokens.len());
    let mut written_state = state.get(..shown).unwrap_or(&state).to_vec();
    // A function calls itself with each key it has: its argument is no key
    // to compute, but the key itself (`lang.md` 2.15).
    let function = loop_data.kind == FixKind::Function;
    let keys: Vec<bool> = written_state.iter().map(|binder| binder.key).collect();
    if function {
        for binder in &mut written_state {
            binder.key = false;
        }
    }
    let matched = state_arguments(
        ctx,
        &closure.env,
        &written_state,
        &written,
        loop_data.kind,
        origin,
    )?;
    let mut terms = matched.terms;
    let mut values = matched.values;
    if function {
        unchanged(
            ctx,
            &closure.env,
            (&written_state, &keys),
            &values,
            &loop_data.entry,
            origin,
        )?;
    }
    for one in &hidden {
        let term = carried_now(ctx, one, origin)?;
        values.push(ctx.eval(term)?);
        terms.push(term);
    }
    // A token the loop captures has, at every `self`, the type it had at
    // the entry: it is asked here as a call asks a found binder
    // (`lang.md` 2.14).
    for one in &tokens {
        let term = meets::at_self(ctx, one, origin)?;
        values.push(ctx.eval(term)?);
        terms.push(term);
    }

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
    let head = ctx.add(Term::Free(local.id), origin);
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

/// LUS6004 at a call of a function to itself that gives a key or a `Type`
/// binder another value than it has: a self call passes every key unchanged,
/// as it passes `T` (`lang.md` 2.15).
fn unchanged<'r>(
    ctx: &mut Ctx<'_, 'r>,
    env: &Env<'r>,
    (state, keys): (&[Binder], &[bool]),
    values: &[Value<'r>],
    entry: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, ()> {
    for (at, binder) in state.iter().enumerate() {
        let (Some(given), Some(found)) = (values.get(at), entry.get(at)) else {
            continue;
        };
        let under = env.extend(
            ctx.cx().region(),
            values.get(..at).unwrap_or_default().iter().cloned(),
        );
        let ty = ctx.eval_in(&under, binder.ty)?;
        let a_type = matches!(ctx.force(&ty)?, Value::Sort(..));
        if !keys.get(at).copied().unwrap_or(false) && !a_type {
            continue;
        }
        match ctx.unify(origin, given, found) {
            Ok(()) => {}
            Err(ElabError::Mismatch(_)) => {
                let names = ctx.names();
                let name = ctx.text_of(binder.name);
                let given = ctx.show(given, &names);
                let found = ctx.show(found, &names);
                let loc = ctx.loc(origin);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE,
                        loc,
                        format!(
                            "this call gives `{name}` the value `{given}` where the function has `{found}`: a call of a function to itself passes every key and every type unchanged"
                        ),
                    )
                    .with_data("binder", Data::str(name))
                    .with_data("given", Data::str(given))
                    .with_data("has", Data::str(found)),
                ));
            }
            Err(other) => return Err(other),
        }
    }
    Ok(())
}

/// The state of the next turn: the arguments matched to the state binders.
///
/// A loop is a runtime callee wherever it stands; a `function` with a
/// measure is the callee its roles say (`lang.md` 2.3 and 2.14). The call is
/// from inside, so a default it leaves out is asked of the checker.
fn state_arguments<'r>(
    ctx: &mut Ctx<'_, 'r>,
    env: &Env<'r>,
    state: &[Binder],
    written: &[Arg],
    kind: FixKind,
    origin: Origin,
) -> Elab<'r, Matched<'r>> {
    let binders = Binders {
        results: Vec::new(),
        env: *env,
        telescope: ctx.cx_mut().store_mut().add_telescope(state),
    };
    let call = Call {
        callee: match kind {
            FixKind::Loop => Some(Callee::Runtime),
            FixKind::Function => None,
        },
        name: None,
        global: None,
        inside: true,
        one_entry: crate::call::OneEntry::No,
        constructor: false,
        tuple: false,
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

/// Brings the binders of a plan into scope as new locals and writes their
/// types out there. Each type is closed over the binders before it, so it is
/// read again on the locals of those, wherever the caller stands. It gives
/// the binders with their types naming those locals, the locals, and their
/// values.
fn open_binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    declared: &[Declared],
) -> Elab<'r, (Vec<Binder>, Vec<LocalId>, Vec<Value<'r>>)> {
    let mut binders = Vec::with_capacity(declared.len());
    let mut locals = Vec::with_capacity(declared.len());
    let mut values = Vec::with_capacity(declared.len());
    for one in declared {
        let env = Env::empty().extend(ctx.cx().region(), values.iter().cloned());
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
        let local = ctx.push_bound(one.sym, binder.name, ty, Some(binder.mark_shim()));
        locals.push(local);
        values.push(Value::free(local));
        let binder = binder.with_ty(written).with_default(default);
        binders.push(binder);
    }
    Ok((binders, locals, values))
}

/// The `Fix` a plan makes, and the type of its fuel binder under its own
/// binders, which is what the first fuel and every call have to give.
struct Made {
    /// The `Fix` term.
    fix: TermId,
    /// The type of the fuel binder, closed over the binders of the `Fix`.
    fuel: Option<TermId>,
}

/// The `Fix` of a plan, built where the caller stands: the binders, the fuel,
/// the name, and the body under `acc(below) = fuel;`.
///
/// It gives too, for each token a loop captures, the first exit whose
/// value took it.
fn assemble<'r>(ctx: &mut Ctx<'_, 'r>, plan: &Plan<'r>) -> Elab<'r, (Made, Vec<Option<Loc>>)> {
    let here = ctx.mark();
    let made = fix_term(ctx, plan);
    ctx.truncate(here);
    made
}

fn fix_term<'r>(ctx: &mut Ctx<'_, 'r>, plan: &Plan<'r>) -> Elab<'r, (Made, Vec<Option<Loc>>)> {
    let first = ctx.mark();
    let (binders, mut over, values) = open_binders(ctx, &plan.declared)?;
    let mut binders = ctx.close_telescope(&binders, &over)?;
    let state = ctx.cx_mut().store_mut().add_telescope(&binders);
    let under_state = Env::empty().extend(ctx.cx().region(), values.iter().cloned());

    // The fuel is the last binder, erased: nothing of an `Acc` is there at
    // runtime (`lang.md` 2.8).
    let fuel = match &plan.fuel {
        Some(built) => {
            let ty = ctx.eval_in(&under_state, built.fuel)?;
            let written = ctx.quote(&ty)?;
            let written = ctx.close_over(written, &over)?;
            let name = ctx.no_name();
            let local = ctx.push_bound(None, name, ty, Some(Mark::Erased));
            binders.push(Binder::new(
                name,
                written,
                Written::from_mark(Mark::Erased),
                false,
            ));
            over.push(local);
            Some((local, ty, written))
        }
        None => None,
    };

    // The result stands under the binders and the fuel.
    let result_ty = ctx.eval_in(&under_state, plan.result)?;
    let result = ctx.quote(&result_ty)?;
    let result = ctx.close_over(result, &over)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    let pi = ctx.add(Term::Pi(telescope, result, PiClass::Computed), plan.origin);
    let pi = ctx.eval(pi)?;

    // The body stands under the binders and then the name. The fuel is
    // taken apart right inside it, and `below` is its field. The locals of
    // the field and of the name are the turn's own.
    let own = ctx.mark();
    let opened = match &fuel {
        Some((local, ty, _)) => Some(fuel_fields(ctx, plan, *local, ty)?),
        None => None,
    };
    let itself = ctx.push_self_loop(
        plan.sym,
        plan.name,
        pi,
        SelfLoopData {
            kind: plan.kind,
            state,
            below: opened.as_ref().map(|opened| opened.below),
            search: plan.search,
            fuel: fuel.as_ref().map(|(_, _, written)| *written),
            entry: values.clone(),
            forward: plan.forward,
        },
    );
    let framed = match &plan.exit {
        Some(exit) => {
            let result = ctx.eval_in(&under_state, exit.value)?;
            let (at_exits, back, took) = exit.tokens.at_exits();
            let meet = match at_exits.is_empty() || exit.tokens.passes_on {
                true => None,
                false => Some(meets::start_turns(ctx, at_exits.len())),
            };
            ctx.exit_frames().push(ExitFrame {
                mark: own,
                itself: Some(itself),
                wraps: exit.wraps,
                leaves: exit.leaves.clone(),
                result,
                tuple: result_ty,
                carried: exit.carried.clone(),
                tokens: at_exits,
                back,
                took,
                meet,
                of_loop: true,
                passes_on: exit.tokens.passes_on,
            });
            Some(meet.is_some())
        }
        None => None,
    };
    let body = turn(ctx, plan, first, &result_ty);
    let body = match opened {
        Some(opened) => body.and_then(|body| fuel_match(ctx, plan, opened, &result_ty, body)),
        None => body,
    };
    let mut took = Vec::new();
    if let Some(meets) = framed {
        ctx.exit_frames().pop();
        if meets {
            took = meets::end_turns(ctx);
        }
    }
    over.push(itself);
    let body = ctx.close_over(body?, &over)?;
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
    let made = Made {
        fix: ctx.add(Term::Fix(id), plan.origin),
        fuel: fuel.map(|(_, _, written)| written),
    };
    Ok((made, took))
}

/// The body of one turn. A state whose address the body takes is a cell
/// from the start of each turn, as a parameter is (`lang.md` 2.10): the
/// states are the locals `first` does not keep.
fn turn<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    first: LocalsMark,
    result: &Value<'r>,
) -> Elab<'r, TermId> {
    let nodes = [lus_syntax::ast::NodeId::Expr(plan.body)];
    crate::memory::with_cells(ctx, first, &nodes, plan.body, plan.origin, &mut |ctx| {
        check(ctx, plan.body, result)
    })
}

/// The fuel taken apart by `acc(below) = fuel;`: the field of its `acc` and
/// the hypothesis of the branch, in scope while the body is read.
struct FuelOpened {
    /// The fuel, which the `Match` takes apart.
    fuel: LocalId,
    /// `Acc`, the type of the fuel.
    acc: TypeConId,
    /// Its one constructor.
    ctor: CtorId,
    /// The names of the fields, for printing.
    names: Vec<Name>,
    /// The locals of the fields, then the one of the hypothesis: the
    /// branch closes over them in that order.
    locals: Vec<LocalId>,
    /// The hypothesis, closed over the fields.
    hypotheses: Vec<Binder>,
    /// `below`, the field, which a call applies.
    below: LocalId,
}

/// Brings the field of the `acc` the fuel is, and the hypothesis that says
/// so, into scope for the body (`lang.md` 2.14).
fn fuel_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    fuel: LocalId,
    fuel_ty: &Value<'r>,
) -> Elab<'r, FuelOpened> {
    let acc = measure::acc_type(ctx, plan.loc)?;
    let Value::TypeCon(found, params) = ctx.force(fuel_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    if found != acc {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let ctor = measure::acc_ctor(ctx, plan.loc)?;
    let fields = field_binders(ctx, ctor)?;
    let mut env = Env::empty().extend(ctx.cx().region(), params.iter().cloned());
    let mut names = Vec::with_capacity(fields.len());
    let mut locals = Vec::with_capacity(fields.len() + 1);
    let mut whole: Vec<Value> = params.iter().cloned().collect();
    for field in &fields {
        let ty = ctx.eval_in(&env, field.ty)?;
        let local = ctx.push_bound(None, field.name, ty, Some(field.mark_shim()));
        env = env.push(ctx.cx().region(), Value::free(local));
        whole.push(Value::free(local));
        names.push(field.name);
        locals.push(local);
    }
    let Some(below) = locals.first().copied() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    // The branch has the hypothesis `Eq(fuel, .Acc(below))` after its field,
    // as every branch has (`lang.md` 2.6). It says nothing a hole reads.
    let hypotheses = match ctx.cx().signature().builtins().type_con(Known::PreludeEq) {
        Some(eq) => {
            let taken = Value::Ctor(ctor, ctx.cx().region().run(whole));
            let args = vec![*fuel_ty, Value::free(fuel), taken];
            let ty = Value::TypeCon(eq, ctx.cx().region().run(args));
            let term = ctx.quote(&ty)?;
            let term = ctx.close_over(term, &locals)?;
            let name = ctx.no_name();
            locals.push(ctx.push_bound(None, name, ty, Some(Mark::Erased)));
            vec![Binder::new(name, term, Written::Ghost, false)]
        }
        None => Vec::new(),
    };
    Ok(FuelOpened {
        fuel,
        acc,
        ctor,
        names,
        locals,
        hypotheses,
        below,
    })
}

/// `acc(below) = fuel;` around the body: a `Match` on the fuel whose one
/// branch is the `acc` constructor (`lang.md` 2.14). A call then computes
/// only when its fuel is a constructor, so a comparison never unfolds a
/// loop without end.
fn fuel_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    opened: FuelOpened,
    result: &Value<'r>,
    body: TermId,
) -> Elab<'r, TermId> {
    let body = ctx.close_over(body, &opened.locals)?;
    let scrutinee = ctx.add(Term::Free(opened.fuel), plan.origin);
    // The motive stands under one binder, the fuel. The type of a loop does
    // not speak of its fuel, so it is the result type whatever the branch
    // taught, and names no binder of its own.
    let motive_name = ctx.no_name();
    let motive = ctx.quote(result)?;
    let names = ctx.cx_mut().store_mut().add_names(&opened.names);
    let hypotheses = ctx.cx_mut().store_mut().add_telescope(&opened.hypotheses);
    let branches = ctx.cx_mut().store_mut().add_branches(&[BranchData {
        ctor: Some(opened.ctor),
        names,
        hypotheses,
        body,
    }]);
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(opened.acc),
        motive_name,
        motive,
        branches,
        default: None,
        on_a_binding: false,
        place: None,
    });
    Ok(ctx.add(Term::Match(id), plan.origin))
}

/// The binders of the fields of a constructor, under the parameters of its
/// type.
fn field_binders<'r>(ctx: &Ctx<'_, 'r>, ctor: CtorId) -> Elab<'r, Vec<Binder>> {
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(binders) = ctx.cx().store().telescope(decl.fields) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok(binders.to_vec())
}

/// What the `Fix` of a plan is entered with.
struct Entry<'e, 'r> {
    /// The first argument of each binder, as terms where the call stands.
    firsts: &'e [TermId],
    /// The same, as values.
    values: &'e [Value<'r>],
    /// For a `loop`, the variables the start values make, which are the first
    /// arguments: a measure over the states is then the same measure over
    /// them (`lang.md` 2.14).
    starts: Option<&'e [LocalId]>,
}

/// The value of the whole form: the `Fix` applied to the first values and,
/// with a measure, to the first fuel (`lang.md` 2.14).
fn applied_fix<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    made: &Made,
    entry: &Entry<'_, 'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let under_firsts = Env::empty().extend(ctx.cx().region(), entry.values.iter().cloned());
    let mut args = entry.firsts.to_vec();
    if let (Some(built), Some(fuel)) = (&plan.fuel, made.fuel) {
        // The first fuel is the measure at the first values, made accessible:
        // `wf_nat(m)`. Where the first values are the variables of the start
        // values, the measure written over the states is opened on those.
        // Written out from the values instead, it would copy each start value
        // into the fuel, and a call in one would stand twice, once where the
        // source does not write it.
        let at_firsts = match entry.starts {
            Some(starts) => {
                lus_core::abstraction::instantiate_locals(ctx.cx_mut(), built.value, starts)?
            }
            None => {
                let value = ctx.eval_in(&under_firsts, built.value)?;
                ctx.quote(&value)?
            }
        };
        let (term, found) = measure::first_fuel(ctx, at_firsts, plan.loc, plan.origin)?;
        // What the `Fix` asks for at the first values is what the first fuel
        // has to prove, so a fuel that does not fit is an error here and no
        // ill-typed term downstream.
        let wanted = ctx.eval_in(&under_firsts, fuel)?;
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
fn a_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: ExprId,
    whole: LevelId,
    origin: Origin,
) -> Elab<'r, TermId> {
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
fn state_prefix<'r>(ctx: &Ctx<'_, 'r>, written: ExprId) -> Elab<'r, (Written, ExprId)> {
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
        AstMark::Tracked => Ok((Written::Tracked, prefix.ty)),
        AstMark::Many => Err(function::plain_prefix_error(
            ctx,
            at,
            "`*` at the head of a state's type says what its class says already: leave it out",
        )),
    }
}

/// A state of class `0` with no start value: the checker finds it at the
/// entry, as an implicit binder of a call is found (`lang.md` 2.14).
fn found_at_entry<'r>(
    ctx: &mut Ctx<'_, 'r>,
    state: &LoopState,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let was = ctx.set_position(Position::Erased);
    let made = ctx.fresh_meta(ty, origin);
    ctx.set_position(was);
    let (term, value) = made?;
    if let Value::Flex(meta, _) = &value {
        let name = ctx.text(state.name.sym).to_string();
        let write = format!("{name} = ...");
        ctx.note_left_out(*meta, crate::ctx::LeftOut { name, write });
        if crate::holes::decides_a_hole(ctx.cx(), ty, 0).is_some() {
            ctx.hole_for_left_out(&value, ty, origin)?;
        }
    }
    Ok(term)
}

/// The first value of a state variable, against its declared type when it has
/// one.
fn first_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    state: &LoopState,
    ty: Option<&Value<'r>>,
) -> Elab<'r, TermId> {
    let (term, _) = first_value_of(ctx, state, ty)?;
    Ok(term)
}

/// The same, with the type it turned out to have. Without `= e` the first
/// value is the variable of the same name outside the loop
/// (`lang.md` 2.14).
fn first_value_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    state: &LoopState,
    ty: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    if let Some(written) = state.start {
        return match ty {
            Some(ty) => Ok((check(ctx, written, ty)?, *ty)),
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
        return Ok((term, *ty));
    }
    Ok((term, found))
}

/// The fuel a call of the name passes: `below(y, p)`, with `y` the measure of
/// the next turn and `p` the proof that it went down (`lang.md` 2.8).
fn next_fuel<'r>(
    ctx: &mut Ctx<'_, 'r>,
    below: LocalId,
    fuel: TermId,
    base: &Env<'r>,
    values: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, TermId> {
    // `below` is the field of the `acc` the body took apart.
    let Some(ty) = ctx
        .local_of(below)
        .filter(|local| local.kind.binds())
        .map(|local| local.ty)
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
    let made: Elab<(TermId, TermId)> = (|ctx: &mut Ctx<'_, 'r>| {
        // `y` is the measure of the next turn. The fuel binder at the new
        // arguments is `Acc(T, less, m)`, and `Acc` holds the measure at its
        // third parameter, so that `m` is what `y` stands for.
        let y_ty = ctx.eval_in(&closure.env, smaller_ty.ty)?;
        let (y, y_value) = ctx.fresh_meta(&y_ty, origin)?;
        let at_arguments = ctx.eval_in(
            &base.extend(ctx.cx().region(), values.iter().cloned()),
            fuel,
        )?;
        let Value::TypeCon(_, params) = ctx.force(&at_arguments)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some(measure) = params.get(2).cloned() else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        ctx.unify(origin, &y_value, &measure)?;
        // The proof stands after `y`, so it speaks of the measure of the next
        // turn and of the one of this turn.
        let env = closure.env.extend(ctx.cx().region(), [y_value]);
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
    let head = ctx.add(Term::Free(below), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[y, proof]);
    Ok(ctx.add(Term::App(head, range), origin))
}

/// Whether a local of this name holds its token whole, not used: the start
/// a state of that name takes when none is written (`lang.md` 2.14).
///
/// # Cost
///
/// One look up of the name, then one pass over the uses noted.
///
/// # Called by
///
/// The reading of the states of a `loop` in this module.
fn named_token_here<'r>(ctx: &Ctx<'_, 'r>, sym: lus_syntax::intern::Symbol) -> bool {
    let Some(at) = ctx.lookup_local(sym) else {
        return false;
    };
    let Some(local) = ctx.local(at) else {
        return false;
    };
    let id = local.id;
    !ctx.token_uses()
        .iter()
        .any(|used| used.root == id && used.fields.is_empty())
}
