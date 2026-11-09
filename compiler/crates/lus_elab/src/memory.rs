//! Memory where an address is a value (`lang.md` 2.10 and 2.11): the
//! literals of a `Part`, the steps `.pointer` and `.dereference`, a local with an
//! address, and a read and a write through an address.
//!
//! Everything here is taken where the library declares `Pointer` in
//! `std.memory`. A library that declares none has no memory.
//!
//! An address gives no right: a read and a write through it are calls of the
//! externs of `memory.lus`, written here as any call is, whose access is a
//! request that the search of `tokens.rs` answers. The moves of the checker
//! that answer a request no token answers as it is have one place each at
//! the end of this file.

use std::collections::BTreeSet;
use std::rc::Rc;

use lus_core::check::typing;
use lus_core::class::Class4;
use lus_core::integer::integer_type_value;
use lus_core::nat::BigUint;
use lus_core::value::{Elim, FormValue, Former, Head, Lazy, Value};
use lus_decide::contents::{Blocked, Normal};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{BinOp, Expr, ExprId, NodeId, Stmt};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Lvl, Mark, MetaId, Name, Origin, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::term::{
    Binder, BranchData, CELL_ACCESS, CELL_AT, CELL_FRAME, Form, LetData, MatchData, Term, Written,
};

use crate::call::{Applied, Entry, apply_named};
use crate::ctx::{Ctx, ErasedAs, InFront, LocalKind, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::holes::Asked;
use crate::hypotheses::Anonymous;
use crate::tokens::Request;

/// Whether the library declares `Pointer`: an address is then a value, and the
/// right to use it a token (`lang.md` 2.10).
pub fn addresses_are_values<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.cx()
        .signature()
        .builtins()
        .global(Known::MemoryPointer)
        .is_some()
}

// ---- the literals of a `Part` ----------------------------------------------------

/// Whether a type is `Part` of `memory.lus`.
fn is_part<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Some(part) = ctx.cx().signature().builtins().type_con(Known::MemoryPart) else {
        return Ok(false);
    };
    Ok(matches!(
        ctx.force(ty)?,
        Value::TypeCon(id, ref args, ..) if id == part && args.is_empty()
    ))
}

/// The two numbers of `m/n`, when an expression is a division of two number
/// literals.
fn fraction_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<(BigUint, BigUint)> {
    let Expr::Binary {
        op: BinOp::Div,
        lhs,
        rhs,
    } = ctx.expr(expr)
    else {
        return None;
    };
    let number = |expr: ExprId| match ctx.expr(expr) {
        Expr::Number(digits) => ctx.text(digits).parse::<BigUint>().ok(),
        _ => None,
    };
    Some((number(lhs)?, number(rhs)?))
}

/// Whether an expression is `m/n` with two number literals, which is one
/// literal where a `Part` is expected and no operator (`lang.md` 2.11). A
/// library that declares no `Part` has no such literal.
pub fn is_fraction<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    ctx.cx()
        .signature()
        .builtins()
        .type_con(Known::MemoryPart)
        .is_some()
        && fraction_of(ctx, expr).is_some()
}

/// A literal of `Part`, where one is expected: `1`, or `m/n` with two
/// numbers that are not zero (`lang.md` 2.11). A zero in either place is
/// LUS2039. `None` for anything else, which is checked as it always is.
pub fn part_literal<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    if !is_part(ctx, expected)? {
        return Ok(None);
    }
    let one = BigUint::from(1u32);
    let zero = BigUint::from(0u32);
    let (numerator, denominator) = match ctx.expr(expr) {
        Expr::Number(digits) => match ctx.text(digits).parse::<BigUint>() {
            Ok(number) if number == one || number == zero => (number, one),
            _ => return Ok(None),
        },
        Expr::Binary { .. } => match fraction_of(ctx, expr) {
            Some(found) => found,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    if numerator == zero || denominator == zero {
        let loc = ctx.expr_loc(expr);
        let text = match ctx.expr(expr) {
            Expr::Number(_) => numerator.to_string(),
            _ => format!("{numerator}/{denominator}"),
        };
        return Err(ElabError::of(
            Diagnostic::new(
                codes::PART_WRITTEN_WITH_A_ZERO,
                loc,
                format!("`{text}` is no part: in `m/n` neither number is zero"),
            )
            .with_data("literal", Data::str(text)),
        ));
    }
    // The literal is the one spelling of its fraction (`lang.md` 2.10).
    let origin = ctx.origin_of_expr(expr);
    let builtins = *ctx.cx().signature().builtins();
    let made = lus_core::part::literal(
        ctx.cx_mut().store_mut(),
        &builtins,
        &numerator,
        &denominator,
        origin,
    );
    made.map(Some).ok_or(ElabError::Core(CoreError::BadId))
}

// ---- the content of an array -------------------------------------------------------

/// `List(Content(T))` and `n` for an `Array(T, n)` that is expected in an
/// erased position: there an array is the list of the contents of its
/// cells, a list of length `n` (`lang.md` 2.10). `None` for any other type
/// and where the program runs.
pub fn content_of_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    if !ctx.stands_erased() {
        return Ok(None);
    }
    let Value::Array(parts) = ctx.force(expected)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(list), Some(content)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(None);
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![parts.0]));
    let cells = lus_core::make::type_con_value(ctx.cx(), list, ctx.cx().region().run(vec![cell]));
    Ok(Some((cells, parts.1)))
}

/// `List(Content(T))` for an erased value of type `Array(T, n)` that is
/// given where no array is asked: it is the list of the contents of its
/// cells there (`lang.md` 2.10). A local the program has in hand is no list.
/// That is the class it is held at, not the mark it is written with: every
/// binder of an erased function is held at `ghost`, marked or not (`lang.md`
/// 1.2).
pub fn array_as_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    if !ctx.stands_erased() {
        return Ok(None);
    }
    let Value::Array(parts) = ctx.force(found)? else {
        return Ok(None);
    };
    if let Some(Term::Var(index)) = ctx.cx().store().term(term)
        && let Some(level) = ctx.depth().0.checked_sub(index.0 + 1)
        && let Some(local) = ctx.local_at(Lvl(level))
        && local.in_hand
    {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(list), Some(content)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(None);
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![parts.0]));
    Ok(Some(lus_core::make::type_con_value(
        ctx.cx(),
        list,
        ctx.cx().region().run(vec![cell]),
    )))
}

/// What a list given where an `Array(T, n)` is asked answers about its
/// length (`lang.md` 2.10).
pub enum Length<'r> {
    /// It has `n` items by conversion.
    Held,
    /// 3.1 proves that it has `n` items: the proof of `Equal(length(list), n)`,
    /// which the list then carries (`lang.md` 2.10).
    Proved(TermId),
    /// Its length is read and is not decided equal to `n`: the length as it
    /// was read, and the error of 3.1 with its counterexample.
    Owed(Value<'r>, Box<crate::holes::HoleError>),
    /// Nothing is settled: the list is no list this library reads, or the
    /// equation waits for an unknown.
    Unknown,
}

/// Whether a list given where an `Array(T, n)` is asked has `n` items
/// (`lang.md` 2.10): `length` of the list converts with `n`, or 3.1 proves
/// `Equal(length(list), n)` from the facts in scope, with the steps of the
/// contents reading the length through what builds the list. The proof is
/// what the list then carries. `cells` is the type of the list.
///
/// The length is also read through what builds the list, as the table of
/// 2.10 reads it: an unknown `n` is that reading, and an error shows it.
pub fn has_the_length<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    cells: &Value<'r>,
    len: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Length<'r>> {
    let Some(item) = crate::content::list_elem(ctx, cells)? else {
        return Ok(Length::Unknown);
    };
    let list = ctx.eval(term)?;
    let mut locals = ctx.scope_locals();
    let read = {
        let (cx, levels) = ctx.core_mut();
        typing::content_length(cx, levels, &mut locals, &list, &item, 0)?
    };
    let Some(read) = read else {
        return Ok(Length::Unknown);
    };
    // A length still unknown is the length of the list given.
    if let Value::Flex(..) = ctx.force(len)? {
        ctx.unify(origin, &read, len)?;
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(nat), Some(length)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeLength),
    ) else {
        return Ok(Length::Unknown);
    };
    let long = {
        let item = ctx.quote(&item)?;
        let head = ctx.add_mention(lus_core::make::Head::Global(length), origin);
        let args = ctx.cx_mut().store_mut().add_terms(&[item, term]);
        let call = ctx.add(Term::App(head, args), origin);
        ctx.eval(call)?
    };
    if crate::call::converts_as_is(ctx, &long, len)? {
        return Ok(Length::Held);
    }
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let goal =
        lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(vec![nat, long, *len]));
    Ok(match ctx.ask(&goal, origin)? {
        Asked::Proved(proof) => Length::Proved(proof),
        // The error states the length as it was read, which is what the
        // steps of the contents made of the list. Where that reading is the
        // length owed, the steps knew more than the goal did, so the error
        // states the length of the goal that failed, not one that holds.
        Asked::Refuted(error) => {
            let read_goal = lus_core::make::type_con_value(
                ctx.cx(),
                eq,
                ctx.cx().region().run(vec![nat, read, *len]),
            );
            match ctx.ask(&read_goal, origin)? {
                Asked::Refuted(shown) => Length::Owed(read, shown),
                Asked::Proved(_) => Length::Owed(long, error),
                Asked::Waits(_) => Length::Owed(read, error),
            }
        }
        Asked::Waits(_) => Length::Unknown,
    })
}

/// The proofs of length still open that the lists `value` gives for arrays
/// carry (`lang.md` 2.10). Each is a hole of the definition, and no unknown
/// of `value`: what is open of such a list is the list.
///
/// # Cost
///
/// One quote of `value` and one walk of the term, each part read once.
///
/// # Called by
///
/// `crate::ctx::Ctx::decide_in_place`.
pub fn open_lengths<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, Vec<MetaId>> {
    let term = ctx.quote(value)?;
    let cx = ctx.cx();
    let mut found = Vec::new();
    let mut seen = BTreeSet::new();
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let node = cx.store().term(at).ok_or(CoreError::BadId)?;
        if let Term::Form(form) = node
            && let Some(Form::Sized(_, proof)) = cx.store().form(form)
            && let Some(Term::Meta(meta) | Term::MetaIn(meta, _)) = cx.store().term(proof)
            && !cx.metas().is_solved(meta)
            && !found.contains(&meta)
        {
            found.push(meta);
        }
        for child in lus_term::children::children(cx.store(), cx.signature(), node)? {
            todo.push(child.term);
        }
    }
    Ok(found)
}

/// A fresh unknown for an erased binder of type `Array(T, n)`, as the list
/// it stands for with the proof of its length (`lang.md` 2.10): an unknown
/// for the list, and a hole of `Equal(length(list), n)`, decided as a proof the
/// call left out is, or first where a hole whose goal holds it is decided
/// (`lang.md` 3.1, "When"). Whatever the unknown is solved to, every term
/// that names the binder names the proof with it. `None` for a binder of any
/// other type.
pub fn sized_meta<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Value::Array(parts) = ctx.force(ty)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(nat), Some(length), Some(content)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeLength),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(None);
    };
    // Both stand in an erased position, also in the body of a function
    // that does not run, where the position says nothing: the proof is a
    // hole of the definition.
    let was = ctx.set_erased(ErasedAs::Argument);
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let (list, list_value) = ctx.fresh_meta(ty, origin)?;
        let cell =
            lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![parts.0]));
        let long = applied(ctx, length, vec![cell, list_value])?;
        let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
        let fact = lus_core::make::type_con_value(
            ctx.cx(),
            eq,
            ctx.cx().region().run(vec![nat, long, parts.1]),
        );
        let (proof, proof_value) = ctx.fresh_meta(&fact, origin)?;
        Ok((list, list_value, proof, proof_value, fact))
    })(ctx);
    ctx.set_position(was);
    let (list, list_value, proof, proof_value, fact) = made?;
    ctx.hole_for_left_out(&proof_value, &fact, origin)?;
    let form = ctx.cx_mut().store_mut().add_form(Form::Sized(list, proof));
    let term = ctx.add(Term::Form(form), origin);
    let value = lus_core::eval::form_value(
        ctx.cx().region(),
        lus_core::value::FormValue::Sized(list_value, proof_value),
    );
    Ok(Some((term, value)))
}

/// The argument a call left out for a binder of type `ty`, as a term of the
/// scope of the call: `term`, whose value is `value`. Where `ty` is an
/// `Array(T, n)` and the argument a list whose `length` does not convert
/// with `n`, the list carries the proof of its length (`lang.md` 2.10): a
/// hole of `Equal(length(list), n)`, decided as a proof the call left out is,
/// or first where a hole whose goal holds it is decided (`lang.md` 3.1,
/// "When"). The argument may still be an unknown here, and its length is
/// owed then too.
pub fn left_out_with_length<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    value: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let Value::Array(parts) = ctx.force(ty)? else {
        return Ok(term);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(nat), Some(length), Some(content)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeLength),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(term);
    };
    // A list that carries its length already, and a variable that is an
    // array, are given as they are. An unknown solved by `sized_meta` is
    // such a list, written as the unknown: its proof is a hole already, and
    // owing the length again would make a second hole of the same list.
    if matches!(
        ctx.cx().store().term(term),
        Some(Term::Form(form)) if matches!(ctx.cx().store().form(form), Some(Form::Sized(..)))
    ) {
        return Ok(term);
    }
    if let Value::Rigid(Head::Form(form), spine) =
        lus_core::eval::force_keeping_lengths(ctx.cx(), *value, 0)?
        && spine.is_empty()
        && matches!(*form, FormValue::Sized(..))
    {
        return Ok(term);
    }
    if let Value::Rigid(Head::Var(level), spine) = ctx.force(value)?
        && spine.is_empty()
        && matches!(
            ctx.force(&crate::moves::local_type(ctx, level)?)?,
            Value::Array(_)
        )
    {
        return Ok(term);
    }
    // An argument still unknown is solved as an unknown list with the proof
    // of its length: a type made before the binder was known to be an array
    // names the argument, and names the proof with it.
    if let Value::Flex(..) = ctx.force(value)? {
        if let Some((_, sized)) = sized_meta(ctx, ty, origin)? {
            ctx.unify(origin, value, &sized)?;
        }
        return Ok(term);
    }
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![parts.0]));
    let long = applied(ctx, length, vec![cell, *value])?;
    if crate::call::converts_as_is(ctx, &long, &parts.1)? {
        return Ok(term);
    }
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let fact = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![nat, long, parts.1]),
    );
    let was = ctx.set_erased(ErasedAs::Argument);
    let made = ctx.fresh_meta(&fact, origin);
    ctx.set_position(was);
    let (proof, proof_value) = made?;
    ctx.hole_for_left_out(&proof_value, &fact, origin)?;
    let form = ctx.cx_mut().store_mut().add_form(Form::Sized(term, proof));
    Ok(ctx.add(Term::Form(form), origin))
}

// ---- the locals with an address ----------------------------------------------------

/// The locals with an address in scope, innermost last, and where each
/// access that a read emptied was emptied.
#[derive(Clone, Default)]
pub struct State<'r> {
    cells: Vec<CellLocal<'r>>,
    moved: Vec<(Lvl, Loc)>,
    /// The path a read or a write that is being elaborated names, as a
    /// message writes it.
    asking: Option<String>,
    /// The reads through a `Frozen` whose scope is open, innermost last
    /// (`lang.md` 4.6).
    thawed: Vec<Thawed>,
    /// How many moves of the checker are being written: nothing is frozen
    /// again between the steps of one move.
    moving: u32,
    /// The cells that ended before what is being elaborated, innermost
    /// last, by the level of each cell and the name of its local.
    ended: Vec<(Lvl, Name)>,
    /// The contents brought to `.Initialized` of a value whose scope is open,
    /// innermost last (`lang.md` 4.6).
    opened: Vec<Opened<'r>>,
    /// The moves written in front of the statement being elaborated, in
    /// the order they were written (`lang.md` 4.6).
    pub(crate) written: Vec<crate::moves::Done<'r>>,
    /// The proofs of a record whose mend waits on the statement after it,
    /// which the mend decides once that statement is elaborated
    /// (`lang.md` 2.10).
    pub(crate) postponed: Vec<crate::moves::Postponed<'r>>,
    /// Whether the moves being written are those of the end of a scope,
    /// which stand after every statement of it: a mend there has no
    /// statement after it to wait on (`lang.md` 2.10).
    pub(crate) at_scope_end: bool,
}

/// A content of a cell brought to `.Initialized` of a value (`lang.md` 4.6): the
/// type of the cell, what the cell held, what it holds from there on, and
/// the proof that the two are equal. A mend that finds the cell still
/// holding the second gives back the first.
#[derive(Clone)]
pub(crate) struct Opened<'r> {
    pub cell: Value<'r>,
    pub held: Value<'r>,
    pub now: Value<'r>,
    pub proof: Value<'r>,
}

/// Notes an opening for the scope that `body` makes.
pub(crate) fn while_opened<'r>(
    ctx: &mut Ctx<'_, 'r>,
    opened: Opened<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    ctx.memory().opened.push(opened);
    let made = body(ctx);
    ctx.memory().opened.pop();
    made
}

/// The proof of `Equal(now, held)`, where an opening in scope brought the
/// content `held` of a cell to `now`. `None` where none did.
pub(crate) fn opened_back<'r>(
    ctx: &mut Ctx<'_, 'r>,
    now: &Value<'r>,
    held: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(sym) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeSymmetry)
    else {
        return Ok(None);
    };
    let openings = ctx.memory().opened.clone();
    for opened in openings.iter().rev() {
        if !crate::call::converts_as_is(ctx, now, &opened.now)?
            || !crate::call::converts_as_is(ctx, held, &opened.held)?
        {
            continue;
        }
        let content = ctx
            .cx()
            .signature()
            .builtins()
            .type_con(Known::PreludeContent);
        let content = content.ok_or(ElabError::Core(CoreError::BadId))?;
        let ty = lus_core::make::type_con_value(
            ctx.cx(),
            content,
            ctx.cx().region().run(vec![opened.cell]),
        );
        let mut terms = Vec::with_capacity(4);
        for part in [&ty, &opened.held, &opened.now, &opened.proof] {
            terms.push(ctx.quote(part)?);
        }
        let head = ctx.add_mention(lus_core::make::Head::Global(sym), origin);
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        return Ok(Some(ctx.add(Term::App(head, range), origin)));
    }
    Ok(None)
}

/// One read through a `Frozen` (`lang.md` 4.6): what `thaw` gave, which is
/// frozen again where the call that read through it gave it back.
#[derive(Clone)]
pub struct Thawed {
    /// The part `thaw` gave: an access of that part is one it gave.
    pub part: Lvl,
    /// The access `thaw` gave, which the request takes.
    pub access: Lvl,
    /// The request that was answered.
    pub origin: Origin,
    /// Whether a move of the checker took a token of that part: what
    /// `thaw` gave was cut, and the request reads a piece of it.
    pub cut: bool,
    /// The tokens of that part in scope where they were last looked at,
    /// each by its path, before the request took the one it asks. `None`
    /// until they are looked at, and after each move.
    pub pieces: Option<Vec<(Lvl, Vec<u32>)>>,
    /// Whether a request took a piece and gave it back: the read is done.
    pub done: bool,
}

/// Whether a move of the checker is being written.
pub fn is_moving<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.memory_now().moving > 0
}

/// Says how many moves are being written, and gives how many were.
pub fn set_moving<'r>(ctx: &mut Ctx<'_, 'r>, moving: u32) -> u32 {
    std::mem::replace(&mut ctx.memory().moving, moving)
}

/// A move of the checker is written: the pieces of every read through a
/// `Frozen` are looked at again under it. `cut` are the parts of the tokens
/// the move takes.
pub fn pieces_changed<'r>(ctx: &mut Ctx<'_, 'r>, cut: &[Lvl]) {
    for read in &mut ctx.memory().thawed {
        read.pieces = None;
        if cut.contains(&read.part) {
            read.cut = true;
            read.done = false;
        }
    }
}

/// Says which tokens of the read through a `Frozen` that gave `part` are in
/// scope, where none are known yet. `true` when they were known and are no
/// longer those: a request took one and gave it back.
pub fn pieces_moved<'r>(ctx: &mut Ctx<'_, 'r>, part: Lvl, pieces: Vec<(Lvl, Vec<u32>)>) -> bool {
    let Some(read) = ctx
        .memory()
        .thawed
        .iter_mut()
        .find(|read| read.part == part)
    else {
        return false;
    };
    if read.done {
        return true;
    }
    match &read.pieces {
        Some(known) => {
            read.done = *known != pieces;
            read.done
        }
        None => {
            read.pieces = Some(pieces);
            false
        }
    }
}

/// The reads through a `Frozen` whose scope is open.
pub fn thawed<'r>(ctx: &Ctx<'_, 'r>) -> Vec<Thawed> {
    ctx.memory_now().thawed.clone()
}

/// What `body` makes in the scope of one read through a `Frozen`.
pub fn in_thawed<'r>(
    ctx: &mut Ctx<'_, 'r>,
    thawed: Thawed,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let known = ctx.memory_now().thawed.len();
    ctx.memory().thawed.push(thawed);
    let made = body(ctx);
    ctx.memory().thawed.truncate(known);
    made
}

/// The path of the source whose read or write asks an access now, when one
/// does: an error of that request names the path.
pub fn asking<'r>(ctx: &Ctx<'_, 'r>) -> Option<String> {
    ctx.memory_now().asking.clone()
}

/// A local with an address (`lang.md` 2.10): it is a cell of the frame from
/// its binding to the `}` of its scope.
#[derive(Clone)]
pub struct CellLocal<'r> {
    /// The name the source gave it.
    name: Name,
    /// The local as it was bound: the value its cell is first written with.
    value: Lvl,
    /// What the cell of the local gave: its address, its access and its
    /// frame mark.
    cell: Lvl,
    /// The type of the cell.
    ty: Value<'r>,
    /// The expressions that give the value of its scope: the cell ends in
    /// front of each.
    leaves: Rc<[ExprId]>,
    /// Where it was bound: the statement or the function that made it.
    site: Loc,
    /// Whether its cell is one of the frame of a task, which the step of an
    /// async function is given and neither makes nor ends (`lang.md` 2.10,
    /// 4.11).
    in_frame: bool,
}

/// A local with an address in scope, as an async function reads it where
/// an `await` stands (`lang.md` 2.10, 4.11).
pub struct CellPlace<'r> {
    /// The level of the local's value, and of what its cell gave.
    pub value: Lvl,
    pub cell: Lvl,
    /// The name the source gave it, where a binding of the source made it.
    pub sym: Option<Symbol>,
    /// Where it was bound.
    pub site: Loc,
    /// The type of the cell.
    pub ty: Value<'r>,
    /// The address of the cell.
    pub at: Value<'r>,
}

/// How a message names the end of the cell of a local, before its name.
const END_OF: &str = "} of ";

/// The names the fields of what a cell gives are written with.
const CELL_FIELDS: [&str; 3] = ["pointer", "access", "frame"];

/// Each local with an address in scope: the level its value was bound at,
/// then the level of what its cell gave.
pub fn cell_levels<'r>(ctx: &Ctx<'_, 'r>) -> Vec<(Lvl, Lvl)> {
    ctx.memory_now()
        .cells
        .iter()
        .map(|cell| (cell.value, cell.cell))
        .collect()
}

/// Each local with an address in scope, with its name, where it was bound,
/// the type of its cell and its address.
pub fn places<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<CellPlace<'r>>> {
    let cells = ctx.memory_now().cells.clone();
    let mut out = Vec::with_capacity(cells.len());
    for cell in cells {
        let at = cell_field(ctx, cell.cell, CELL_AT, Origin::CHECKER)?;
        let at = ctx.eval(at)?;
        let sym = ctx.local(cell.value.0 as usize).and_then(|local| local.sym);
        out.push(CellPlace {
            value: cell.value,
            cell: cell.cell,
            sym,
            site: cell.site,
            ty: cell.ty,
            at,
        });
    }
    Ok(out)
}

/// The content and the part of the access in scope at an address, with
/// nothing taken: what the cell holds where the checker stands.
pub fn held_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    let access = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryAccess)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let held = match crate::tokens::token_at(ctx, Former::Global(access), at, Origin::CHECKER)? {
        Some(held) => arguments_of(ctx, &held, access, 4)?,
        None => None,
    };
    Ok(held.and_then(|args| Some((*args.get(2)?, *args.get(3)?))))
}

/// `name = in_frame(address)`, in the step of an async function: `name` is
/// a local with an address whose cell is the one at `address` in the
/// task's frame, whose access is in scope (`lang.md` 2.10, 4.11). Nothing
/// is made and nothing is written: the cell is the frame's, and so is its
/// end. What the local is bound to is a tuple of the address alone, read
/// through by name as the cell of any local is.
pub fn in_frame<'r>(
    ctx: &mut Ctx<'_, 'r>,
    sym: Symbol,
    address: ExprId,
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let bad = || ElabError::Core(CoreError::BadId);
    let (at, at_ty) = infer(ctx, address)?;
    let held = pointee(ctx, &at_ty)?.ok_or_else(bad)?;
    let held_term = ctx.quote(&held)?;
    let cell_ty = form_type(ctx, Form::Cell(held_term))?;
    let cell_ty_term = ctx.quote(&cell_ty)?;
    let Some(Term::TupleTy(telescope, class)) = ctx.cx().store().term(cell_ty_term) else {
        return Err(bad());
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or_else(bad)?
        .to_vec();
    let given = binders.get(..=CELL_AT as usize).ok_or_else(bad)?.to_vec();
    let given = ctx.cx_mut().store_mut().add_telescope(&given);
    let given_term = ctx.add(Term::TupleTy(given, class), origin);
    let given_ty = ctx.eval(given_term)?;
    let fields = ctx.cx_mut().store_mut().add_terms(&[at]);
    let tuple = ctx.add(Term::Tuple(given_term, fields), origin);
    let tuple_value = ctx.eval(tuple)?;
    let name = ctx.name(sym);
    let here = ctx.locals_len();
    let known = ctx.memory_now().cells.len();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let cell = ctx.push_defined(Some(sym), name, given_ty, tuple_value);
        let site = ctx.loc(origin);
        ctx.memory().cells.push(CellLocal {
            name,
            value: cell,
            cell,
            ty: held,
            leaves: Rc::from(Vec::new()),
            site,
            in_frame: true,
        });
        let inner = body(ctx)?;
        Ok(binding(
            ctx,
            name,
            given_term,
            Written::None,
            tuple,
            inner,
            origin,
        ))
    })(ctx);
    ctx.memory().cells.truncate(known);
    ctx.truncate_locals(here);
    made
}

/// `outer(at, field, is)` of `memory.lus`, C's `container_of` (`lang.md`
/// 2.10): the form `Outer`. `at` runs; `field` is read where nothing runs
/// and its normal form is the address of a field of a record, `Field` or
/// `Arm`, whatever term wrote it; `is`, found by 3.2 where it is left out,
/// says `at` is that address. It is a `Pointer` of the record, and is the
/// record's address.
pub fn outer_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    args: lus_syntax::ast::Range<lus_syntax::ast::Arg>,
    expected: Option<&Value<'r>>,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let loc = ctx.loc(origin);
    let given = ctx.args(args);
    let named = |ctx: &Ctx<'_, 'r>, name: &str| {
        given
            .iter()
            .find(|arg| arg.name.is_some_and(|one| ctx.text(one.sym) == name))
            .map(|arg| arg.value)
    };
    let (Some(at), Some(field)) = (named(ctx, "at"), named(ctx, "field")) else {
        return Err(ElabError::of(Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            "`outer` takes `at`, the address of the field, and `field`, the address of that field of the record: `outer(at = link, field = node.link.pointer)`".to_string(),
        )));
    };
    let (at_term, at_ty) = infer(ctx, at)?;
    // The field is read where nothing runs, and its normal form names it.
    let was = ctx.set_erased(ErasedAs::Binding);
    let field_term = check(ctx, field, &at_ty);
    ctx.set_position(was);
    let field_term = field_term?;
    let field_value = ctx.eval(field_term)?;
    let normal = ctx.force(&field_value)?;
    let is_field = matches!(
        normal,
        Value::Rigid(Head::Form(form), _)
            if matches!(*form, FormValue::Field(..) | FormValue::Arm(..))
    );
    if !is_field {
        let names = ctx.names();
        let shown = ctx.show(&field_value, &names);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::NO_SUCH_FIELD,
                ctx.expr_loc(field),
                format!(
                    "`{shown}` is no address of a field of a record: `outer` gives the record whose field is at `at`, and `field` names that field, as `node.link.pointer`"
                ),
            )
            .with_data("field", Data::str(shown)),
        ));
    }
    let field_term = ctx.quote(&normal)?;
    let equal = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let at_value = ctx.eval(at_term)?;
    let claim = lus_core::make::type_con_value(
        ctx.cx(),
        equal,
        ctx.cx().region().run(vec![at_ty, at_value, normal]),
    );
    let proof = match named(ctx, "is") {
        Some(is) => {
            let was = ctx.set_erased(ErasedAs::Binding);
            let proof = check(ctx, is, &claim);
            ctx.set_position(was);
            proof?
        }
        None => match ctx.ask(&claim, origin)? {
            Asked::Proved(proof) => proof,
            _ => {
                let names = ctx.names();
                let shown = ctx.show(&claim, &names);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::EQUALITY_HOLE_FAILS,
                        loc,
                        format!("`outer` asks `{shown}`, and nothing in scope says so"),
                    )
                    .with_data("goal", Data::str(shown)),
                ));
            }
        },
    };
    let form = Form::Outer(at_term, field_term, proof);
    let ty = match form_judged(ctx, form)? {
        Ok(ty) => ty,
        Err(_) => return Err(ElabError::Core(CoreError::Malformed)),
    };
    let form = ctx.cx_mut().store_mut().add_form(form);
    let term = ctx.add(Term::Form(form), origin);
    match expected {
        Some(expected) => {
            let term = crate::expr::check_against(ctx, term, &ty, expected, origin)?;
            Ok((term, *expected))
        }
        None => Ok((term, ty)),
    }
}

/// `name: T = .C(...)`, where the constructor leaves fields
/// `.Uninitialized` (`lang.md` 2.10): the local is a cell from the start,
/// made empty, and the constructor is started in it as a write of the
/// whole cell does. The name stands for the cell, as for any local with an
/// address, and the cell ends in front of each expression that gives the
/// value of `scope`, around what `body` makes.
pub fn start_local<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (sym, declared, value): (Symbol, ExprId, ExprId),
    (scope, origin): (ExprId, Origin),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let (ty_term, written) = crate::function::binding_type(ctx, declared)?;
    let ty = ctx.eval(ty_term)?;
    if written == Written::Ghost
        || !addresses_are_values(ctx)
        || ctx.position() != Position::Runtime
        || ctx.stands_erased()
    {
        return Err(empty_field_where_nothing_runs(ctx, value));
    }
    let form = Form::Cell(ty_term);
    let cell_ty = form_type(ctx, form)?;
    let form = ctx.cx_mut().store_mut().add_form(form);
    let cell_term = ctx.add(Term::Form(form), origin);
    let cell_ty_term = ctx.quote(&cell_ty)?;
    let name = ctx.name(sym);
    let leaves = scope_leaves(ctx, scope);
    let here = ctx.locals_len();
    let known = ctx.memory_now().cells.len();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let cell = ctx.push_bound(Some(sym), name, cell_ty, None);
        let site = ctx.loc(origin);
        ctx.memory().cells.push(CellLocal {
            name,
            value: cell,
            cell,
            ty,
            leaves: Rc::clone(&leaves),
            site,
            in_frame: false,
        });
        let at_term = cell_field(ctx, cell, CELL_AT, origin)?;
        let start = Write {
            at: ctx.eval(at_term)?,
            at_term,
            at_ty: ref_of(ctx, ty)?,
            cell: ty,
            index: None,
            depth: ctx.depth(),
            value,
            text: ctx.text_of(name),
            origin,
        };
        let inner = start.start(ctx, expected, body)?;
        Ok(binding(
            ctx,
            name,
            cell_ty_term,
            Written::None,
            cell_term,
            inner,
            origin,
        ))
    })(ctx);
    ctx.memory().cells.truncate(known);
    ctx.truncate_locals(here);
    made
}

/// A local held at `ghost`, or one where nothing runs, has no cell: no field
/// of it is left `.Uninitialized` (`lang.md` 2.10).
fn empty_field_where_nothing_runs<'r>(ctx: &Ctx<'_, 'r>, value: ExprId) -> ElabError<'r> {
    ElabError::of(Diagnostic::new(
        codes::ERASED_DEFINITION_USED_AT_RUNTIME,
        ctx.expr_loc(value),
        "a field is left `.Uninitialized` in a cell, and a local held where nothing runs has none"
            .to_string(),
    ))
}

/// What a field of the cell of a local is written as in a message, when
/// the local at that level is what a cell gave.
pub fn cell_field_text<'r>(ctx: &Ctx<'_, 'r>, root: Lvl, field: u32) -> Option<&'static str> {
    let state = ctx.memory_now();
    state.cells.iter().find(|cell| cell.cell == root)?;
    CELL_FIELDS.get(field as usize).copied()
}

/// The local with an address that a name of the source reaches.
fn cell_of_name<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<CellLocal<'r>> {
    let Expr::Name(name) = ctx.expr(expr) else {
        return None;
    };
    let level = ctx.local(ctx.lookup_local(name.sym)?)?.level;
    cell_at(ctx, level)
}

/// Whether the local bound at that level has an address (`lang.md` 2.10).
pub(crate) fn has_a_cell<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> bool {
    cell_at(ctx, level).is_some()
}

/// The local with an address whose value was bound at that level.
fn cell_at<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> Option<CellLocal<'r>> {
    let state = ctx.memory_now();
    state
        .cells
        .iter()
        .rev()
        .find(|cell| cell.value == level)
        .cloned()
}

/// A field of what the cell of a local gave.
fn cell_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: Lvl,
    field: u32,
    origin: Origin,
) -> Elab<'r, TermId> {
    let ix = cell
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let var = ctx.add(Term::Var(ix), origin);
    let name = ctx.made_name(CELL_FIELDS.get(field as usize).copied().unwrap_or("_"));
    Ok(ctx.add(Term::Proj(var, field, name), origin))
}

/// The variable at a level, where the checker stands.
pub(crate) fn var<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl, origin: Origin) -> Elab<'r, TermId> {
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    Ok(ctx.add(Term::Var(ix), origin))
}

/// What an address of this type points to, when it is a `Pointer(T)`.
pub fn pointee<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let forced = ctx.force(ty)?;
    Ok(lus_core::check::tokens::pointee(ctx.cx(), &forced, 0)?)
}

/// `Pointer(ty)`.
pub(crate) fn ref_of<'r>(ctx: &Ctx<'_, 'r>, ty: Value<'r>) -> Elab<'r, Value<'r>> {
    Ok(lus_core::check::tokens::ref_of(ctx.cx(), ty, 0)?)
}

/// A declared name of the library applied to these arguments.
pub(crate) fn applied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: impl Into<Former>,
    args: Vec<Value<'r>>,
) -> Elab<'r, Value<'r>> {
    match former.into() {
        Former::Global(global) => {
            let head = ctx.add_mention(lus_core::make::Head::Global(global), Origin::CHECKER);
            let head = ctx.eval(head)?;
            Ok(lus_core::eval::apply(
                ctx.cx(),
                head,
                ctx.cx().region().run(args),
            )?)
        }
        former @ Former::Type(_) => Ok(former.applied(ctx.cx(), ctx.cx().region().run(args))),
    }
}

/// The arguments of a type that is this former applied to as many.
/// How many arguments `Shell` of `memory.lus` takes: the four of an
/// `Access`, then `taken` and `kept` (`lang.md` 2.10).
pub(crate) const SHELL_ARITY: usize = 6;

pub(crate) fn arguments_of<'r>(
    ctx: &Ctx<'_, 'r>,
    ty: &Value<'r>,
    former: impl Into<Former>,
    arity: usize,
) -> Elab<'r, Option<Vec<Value<'r>>>> {
    let forced = ctx.force(ty)?;
    Ok(former
        .into()
        .arguments(&forced)
        .filter(|args| args.len() == arity)
        .map(|args| args.to_vec()))
}

/// The type of a built-in form of memory where the checker stands.
fn form_type<'r>(ctx: &mut Ctx<'_, 'r>, form: Form) -> Elab<'r, Value<'r>> {
    form_judged(ctx, form)?.map_err(|_| ElabError::Core(CoreError::Malformed))
}

/// The same, or why the core refuses the form there.
pub(crate) fn form_judged<'r>(
    ctx: &mut Ctx<'_, 'r>,
    form: Form,
) -> Elab<'r, lus_core::check::tokens::Judged<'r>> {
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    Ok(lus_core::check::tokens::form_type(
        cx,
        levels,
        &mut locals,
        form,
        0,
    )?)
}

/// `u64` of `fixed_integers.lus`, the type of an index: `FixedInteger(.Unsigned, .Bits64)`.
fn index_type<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Value<'r>> {
    Ok(integer_type_value(ctx.cx(), IntegerType::U64, 0)?)
}

/// The expressions that give the value of a block (`lang.md` 2.10): its
/// last expression, through a block and the branches of a `match`, the
/// branches after an `else`, and a block with no value itself. A `loop` in
/// that place is one of them: its body is a scope of its own.
pub fn scope_leaves<'r>(ctx: &Ctx<'_, 'r>, block: ExprId) -> Rc<[ExprId]> {
    let mut leaves = Vec::new();
    let mut todo = vec![block];
    while let Some(expr) = todo.pop() {
        match ctx.expr(expr) {
            Expr::Block { stmts, tail } => {
                for stmt in ctx.stmt_list(stmts) {
                    if let Stmt::Let {
                        exits: Some(exits), ..
                    } = ctx.stmt(stmt)
                    {
                        let bodies = ctx.ast().map_or(Vec::new(), |ast| {
                            ast.branches(exits).iter().map(|one| one.body).collect()
                        });
                        todo.extend(bodies);
                    }
                }
                match tail {
                    Some(tail) => todo.push(tail),
                    None => leaves.push(expr),
                }
            }
            Expr::Match { branches, .. } => {
                let bodies = ctx.ast().map_or(Vec::new(), |ast| {
                    ast.branches(branches).iter().map(|one| one.body).collect()
                });
                todo.extend(bodies);
            }
            _ => leaves.push(expr),
        }
    }
    leaves.into()
}

/// The local a path starts at, and whether the path is the local alone,
/// when it goes through no `.dereference`.
fn root_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<(Symbol, bool)> {
    let mut at = expr;
    let mut alone = true;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(name) => return Some((name.sym, alone)),
            Expr::Path { base, .. } | Expr::Index { base, .. } => {
                alone = false;
                at = base;
            }
            _ => return None,
        }
    }
    None
}

/// Whether `.pointer` is taken of the local, or of a part of it, under these
/// nodes. A local that is an address is only gone through by a longer path.
fn address_taken<'r>(ctx: &Ctx<'_, 'r>, sym: Symbol, is_ref: bool, nodes: &[NodeId]) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let mut todo = nodes.to_vec();
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node
            && let Expr::AddressOf(inner) = *ast.expr(expr)
            && let Some((root, alone)) = root_of(ctx, inner)
            && root == sym
            && (alone || !is_ref)
        {
            return true;
        }
        ast.children_into(node, &mut todo);
    }
    false
}

/// Whether a type holds an `Array` that is not behind a `Pointer`.
fn holds_array<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, rec: u32) -> Elab<'r, bool> {
    if rec > 16 {
        return Ok(false);
    }
    let forced = ctx.force(ty)?;
    if matches!(forced, Value::Array(_)) {
        return Ok(true);
    }
    let stand_in = Value::var(Lvl(u32::MAX));
    let Some(fields) = crate::path::fields_of(ctx, &forced, &stand_in)? else {
        return Ok(false);
    };
    for field in fields {
        // A field written `ghost` or `tracked` is nothing at runtime (`lang.md`
        // 1.2), and holds no array whatever its type.
        if matches!(field.written, Written::Ghost | Written::Tracked) {
            continue;
        }
        if holds_array(ctx, &field.ty, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What the rest of a scope makes.
pub type Rest<'a, 'r> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>;

/// Makes a cell of each local bound since `first` that has an address
/// (`lang.md` 2.10): one whose `.pointer` is taken under `nodes`, its scope, or
/// whose type holds an `Array` not behind a `Pointer`. The cell is bound in
/// front of what `body` makes and written with the value of the local, so
/// its whole access is in scope from there with no name. `leaves` are the
/// expressions that give the value of the scope.
pub fn with_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    first: usize,
    nodes: &[NodeId],
    scope: ExprId,
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    // An erased function runs nothing, and holds every binder at `ghost`: none
    // is a place, so none has a cell (`lang.md` 1.2 and 2.10).
    if !addresses_are_values(ctx) || ctx.position() != Position::Runtime || ctx.stands_erased() {
        return body(ctx);
    }
    let mut found = Vec::new();
    for at in first..ctx.locals_len() {
        let Some(local) = ctx.local(at).cloned() else {
            continue;
        };
        let Some(sym) = local.sym else {
            continue;
        };
        let bound = matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_));
        if !bound || !local.in_program && !matches!(local.kind, LocalKind::Defined(_)) {
            continue;
        }
        if local.mark == Some(Mark::Erased) || local.tracked || cell_at(ctx, local.level).is_some()
        {
            continue;
        }
        if matches!(
            crate::roles::class_here(ctx, &local.ty)?,
            Class4::Zero | Class4::Tracked
        ) {
            continue;
        }
        let is_ref = pointee(ctx, &local.ty)?.is_some();
        // A local the checker writes, a name with `#` that no source can
        // write, as the state an async function's step takes apart, is
        // taken apart and never indexed; so is a parameter of the future of
        // an async function, which only gathers them in a tuple. Either has
        // a cell only where its address is taken (`lang.md` 2.5, 2.10).
        let written = ctx.session().interner.get(sym).contains('#') || in_a_future(ctx);
        if address_taken(ctx, sym, is_ref, nodes) || !written && holds_array(ctx, &local.ty, 0)? {
            found.push((local.name, local.level, local.ty));
        }
    }
    if found.is_empty() {
        return body(ctx);
    }
    let leaves = scope_leaves(ctx, scope);
    cells(ctx, &found, &leaves, origin, body)
}

/// Whether the definition being elaborated is the future of an async
/// function, `name#future`, which the checker writes (`lang.md` 2.5).
///
/// Cost: one lookup of the definition's name.
/// Invariants: none.
/// Mirrors: none.
/// Called by: [`with_cells`].
fn in_a_future<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    let suffix = lus_syntax::ast::MachinePart::Future.suffix();
    ctx.definition().is_some_and(|definition| {
        ctx.session()
            .interner
            .get(definition.sym)
            .ends_with(&suffix)
    })
}

/// What the target of a write runs before its cell is reached, in order:
/// its indices, and the value its first address is (`lang.md` 2.10). The
/// operators in them are bound in front of the statement.
pub fn target_parts<'r>(ctx: &mut Ctx<'_, 'r>, target: ExprId) -> Vec<ExprId> {
    let mut parts = Vec::new();
    if !is_memory(ctx, target) {
        return parts;
    }
    let mut at = target;
    for _ in 0..crate::path::MAX_PATH {
        let base = match ctx.expr(at) {
            Expr::Deref(base) | Expr::Path { base, .. } => base,
            Expr::Index { base, index } => {
                parts.push(index);
                base
            }
            _ => break,
        };
        if !is_memory(ctx, base) {
            parts.push(base);
            break;
        }
        at = base;
    }
    parts.reverse();
    parts
}

/// The cells of these locals, one inside the other, around what `body`
/// makes.
fn cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: &[(Name, Lvl, Value<'r>)],
    leaves: &Rc<[ExprId]>,
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(((name, level, ty), rest)) = found.split_first() else {
        return body(ctx);
    };
    let builtins = *ctx.cx().signature().builtins();
    let write = builtins
        .global(Known::MemoryWrite)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let here = ctx.locals_len();
    let known = ctx.memory_now().cells.len();
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        // The cell has the type of the local with its erased value
        // parameters left out, so `x.pointer` is a `Pointer` of that some-type, and
        // the cell takes any value of it (`lang.md` 2.10).
        let held = match crate::some::of_type(ctx, ty, origin)? {
            Some(some) => some,
            None => *ty,
        };
        let ty_term = ctx.quote(&held)?;
        let form = Form::Cell(ty_term);
        let cell_ty = form_type(ctx, form)?;
        let form = ctx.cx_mut().store_mut().add_form(form);
        let cell_term = ctx.add(Term::Form(form), origin);
        let cell_ty_term = ctx.quote(&cell_ty)?;
        let cell = ctx.push_bound(None, *name, cell_ty, None);
        // The cell is written with the value of the local, which moves in,
        // packed where the cell leaves parameters out.
        let at = cell_field(ctx, cell, CELL_AT, origin)?;
        let at_ty = ref_of(ctx, held)?;
        let value = var(ctx, *level, origin)?;
        crate::tokens::used(ctx, value, ctx.loc(origin));
        let text = ctx.text_of(*name);
        let floor = ctx.request_floor();
        let wrote = apply_named(
            ctx,
            write,
            &[
                ("at", Entry::Term(at, at_ty)),
                ("value", Entry::Term(value, *ty)),
            ],
            origin,
            &format!("the binding of `{text}`"),
        )?;
        crate::tokens::settle_statement(ctx, floor)?;
        let wrote_result = wrote.result;
        let wrote_ty = ctx.quote(&wrote_result)?;
        ctx.push_bound(None, *name, wrote_result, None);
        let site = ctx.loc(origin);
        ctx.memory().cells.push(CellLocal {
            name: *name,
            value: *level,
            cell,
            ty: held,
            leaves: Rc::clone(leaves),
            site,
            in_frame: false,
        });
        let inner = cells(ctx, rest, leaves, origin, body)?;
        let inner = binding(
            ctx,
            *name,
            wrote_ty,
            Written::None,
            wrote.term,
            inner,
            origin,
        );
        Ok(binding(
            ctx,
            *name,
            cell_ty_term,
            Written::None,
            cell_term,
            inner,
            origin,
        ))
    })(ctx);
    ctx.memory().cells.truncate(known);
    ctx.truncate_locals(here);
    made
}

/// One binding around what follows it.
pub(crate) fn binding<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Name,
    ty: TermId,
    written: Written,
    value: TermId,
    body: TermId,
    origin: Origin,
) -> TermId {
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written,
        value,
        body,
    });
    ctx.add(Term::Let(id), origin)
}

/// Ends the cell of each local whose scope gives its value at `leaf`, in
/// front of what `body` makes (`lang.md` 2.10): the innermost first. The
/// access is asked whole, with a content that is `.Uninitialized` or of class `free`
/// (LUS4019, LUS4006), and the end uses it.
pub fn end_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    leaf: ExprId,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let ending: Vec<CellLocal> = ctx
        .memory_now()
        .cells
        .iter()
        .rev()
        .filter(|cell| !cell.in_frame && cell.leaves.contains(&leaf))
        .cloned()
        .collect();
    if ending.is_empty() {
        return body(ctx);
    }
    let here = ctx.locals_len();
    let checkpoint = ctx.checkpoint();
    let made = ends(ctx, &ending, (leaf, expected), body);
    ctx.truncate_locals(here);
    let Err(error) = made else {
        return made;
    };
    // A path that gives an `Exited` never gets to the `}`, so the cells
    // whose scope it leaves owe nothing there (`lang.md` 2.6). Only an end
    // that fails is asked this.
    ctx.rewind(checkpoint);
    let again = ctx.checkpoint();
    match body(ctx) {
        Ok(term) if crate::block::is_exited_end(ctx, term) => Ok(term),
        _ => {
            ctx.rewind(again);
            Err(error)
        }
    }
}

fn ends<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ending: &[CellLocal<'r>],
    (leaf, expected): (ExprId, &Value<'r>),
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some((cell, rest)) = ending.split_first() else {
        return body(ctx);
    };
    let origin = ctx.origin_of_expr(leaf);
    let loc = ctx.expr_loc(leaf);
    let text = ctx.text_of(cell.name);
    let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
    let at = ctx.eval(at)?;
    // An array whose cells are not of class `free` is asked `.Uninitialized`: where
    // each of its cells is `.Uninitialized`, the request gathers them, as any
    // request that asks `.Uninitialized` does (`lang.md` 2.10, 4.6). The move is
    // written here, and the end asked again under it. Where the array holds
    // something else, the end asks what it holds, and says why that cannot
    // end.
    let gathers = matches!(ctx.force(&cell.ty)?, Value::Array(_))
        && crate::roles::class_here(ctx, &cell.ty)? != Class4::Many;
    // A variant of a class not `free` is asked `.Uninitialized` too: where its access
    // states its constructor, the cell is cut and mended to `.Uninitialized` from
    // the fields of that constructor (`lang.md` 2.10, 4.6).
    let empties = !gathers
        && lus_core::check::tokens::variant(ctx.cx(), &cell.ty, 0)?
        && crate::roles::class_here(ctx, &cell.ty)? != Class4::Many;
    let mut found = None;
    if gathers || empties {
        let uninit = ctx
            .cx()
            .signature()
            .builtins()
            .ctor(Known::PreludeContentUninitialized)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let empty =
            lus_core::make::ctor_value(ctx.cx(), uninit, ctx.cx().region().run(vec![cell.ty]));
        let checkpoint = ctx.checkpoint();
        match ask_end(ctx, cell, &at, Some(empty), (&text, loc, origin)) {
            Ok(asked) => found = Some(asked),
            Err(ElabError::Move(made))
                if empties || matches!(made.kind, crate::moves::Kind::Gather { .. }) =>
            {
                return crate::moves::write_here(ctx, checkpoint, made, expected, &mut |ctx| {
                    ends(ctx, ending, (leaf, expected), &mut *body)
                });
            }
            Err(error @ ElabError::Move(_)) => return Err(error),
            Err(_) => ctx.rewind(checkpoint),
        }
    }
    let (held, node) = match found {
        Some(asked) => asked,
        None => ask_end(ctx, cell, &at, None, (&text, loc, origin))?,
    };
    if !is_uninit(ctx, &held)? && crate::roles::class_here(ctx, &cell.ty)? != Class4::Many {
        return Err(cannot_die(ctx, loc, &text, &cell.ty, "dropped"));
    }
    let frame = cell_field(ctx, cell.cell, CELL_FRAME, origin)?;
    crate::tokens::used(ctx, frame, loc);
    let form = ctx.cx_mut().store_mut().add_form(Form::End(frame, node));
    let end = ctx.add(Term::Form(form), origin);
    let (unit, _) = crate::block::unit_of(ctx, loc)?;
    let unit_ty = lus_core::make::type_con_value(ctx.cx(), unit, ctx.cx().region().run(Vec::new()));
    let unit_term = ctx.quote(&unit_ty)?;
    let hidden = ctx.no_name();
    ctx.push_bound(None, hidden, unit_ty, None);
    ctx.memory().ended.push((cell.cell, cell.name));
    let inner = ends(ctx, rest, (leaf, expected), body);
    ctx.memory().ended.pop();
    let inner = inner?;
    Ok(binding(
        ctx,
        hidden,
        unit_term,
        Written::None,
        end,
        inner,
        origin,
    ))
}

/// Asks the whole access of the cell of a local at its address, for its
/// end: at the content `content_asked`, or at whatever it holds, which the
/// token found fixes. Gives the content and the node the token stands at.
fn ask_end<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &CellLocal<'r>,
    at: &Value<'r>,
    content_asked: Option<Value<'r>>,
    (text, loc, origin): (&str, Loc, Origin),
) -> Elab<'r, (Value<'r>, TermId)> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(content)) = (
        builtins.global(Known::MemoryAccess),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    // Part 1 is asked as any request asks it: pieces are mended and parts
    // joined to answer it (`lang.md` 4.6).
    let was = ctx.set_erased(ErasedAs::Argument);
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let held = match &content_asked {
            Some(asked) => *asked,
            None => {
                let held = lus_core::make::type_con_value(
                    ctx.cx(),
                    content,
                    ctx.cx().region().run(vec![cell.ty]),
                );
                ctx.fresh_meta(&held, origin)?.1
            }
        };
        let whole = lus_core::check::tokens::whole(ctx.cx())?;
        let asked = applied(ctx, access, vec![cell.ty, *at, held, whole])?;
        let (node, stands_for) = ctx.fresh_meta(&asked, origin)?;
        Ok((held, asked, node, stands_for))
    })(ctx);
    ctx.set_position(was);
    let (held, asked, node, stands_for) = made?;
    let own: Vec<_> = match &held {
        Value::Flex(meta, _) => vec![*meta],
        _ => Vec::new(),
    };
    let request = Request {
        name: "access".to_string(),
        callee: Some(format!("{END_OF}{text}")),
        back: false,
        ty: asked,
        stands_for,
        node,
        origin,
        limit: ctx.locals_len(),
        depth: ctx.depth(),
        builds: ctx.builds(),
        within: None,
        own: own.into(),
        fact: false,
        proposition: false,
        after: None,
        field: false,
    };
    match crate::tokens::ask_last(ctx, &request) {
        Ok(()) => {}
        Err(ElabError::Plain(found)) if found.code == codes::NO_ACCESS_HERE => {
            let went = found
                .message
                .split_once("`access`: ")
                .map(|(_, went)| format!(": {went}"))
                .unwrap_or_default();
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::ACCESS_NOT_WHOLE,
                    loc,
                    format!("the access of `{text}` is not whole at the `}}` of its scope{went}"),
                )
                .with_data("local", Data::str(text)),
            ));
        }
        Err(ElabError::Plain(found)) if found.code == codes::ACCESS_NOT_WHOLE => {
            return Err(not_whole_at_end(found, &request.name, loc, text));
        }
        Err(other) => return Err(other),
    }
    Ok((held, node))
}

/// LUS4019 of the end of the cell of a local, from the error of its request
/// for part 1: the part that is here and where each other part went, said
/// of the local (`lang.md` 4.6). An error of another request, as one that a
/// mend asks of a field, is left as it is.
fn not_whole_at_end<'r>(
    found: Box<Diagnostic>,
    binder: &str,
    loc: Loc,
    text: &str,
) -> ElabError<'r> {
    let data = |key: &str| {
        found
            .data
            .iter()
            .find(|(name, _)| *name == key)
            .map(|(_, value)| value.clone())
    };
    let (Some(Data::Str(asked_of)), Some(Data::Str(here))) = (data("binder"), data("part")) else {
        return ElabError::Plain(found);
    };
    if asked_of != binder {
        return ElabError::Plain(found);
    }
    let went = match data("went") {
        Some(Data::List(went)) => went,
        _ => Vec::new(),
    };
    let mut message = format!("`{text}` needs part 1 at the `}}` of its scope: {here} is here");
    for one in &went {
        if let Data::Str(one) = one {
            message.push_str(", ");
            message.push_str(one);
        }
    }
    let mut diagnostic = Diagnostic::new(codes::ACCESS_NOT_WHOLE, loc, message)
        .with_data("local", Data::str(text))
        .with_data("part", Data::str(here));
    if !went.is_empty() {
        diagnostic = diagnostic.with_data("went", Data::List(went));
    }
    ElabError::of(diagnostic)
}

/// The local whose cell ended before this point and whose address `asked`
/// names, as the source writes it: an access there ended with the cell.
pub(crate) fn ended_at<'r>(ctx: &mut Ctx<'_, 'r>, asked: &Value<'r>) -> Elab<'r, Option<String>> {
    let ended = ctx.memory_now().ended.clone();
    if ended.is_empty() {
        return Ok(None);
    }
    let levels = crate::facts::levels_of(ctx, std::slice::from_ref(asked))?;
    Ok(ended
        .iter()
        .rev()
        .find(|(cell, _)| levels.contains(cell))
        .map(|(_, name)| ctx.text_of(*name)))
}

/// Whether a part is 1, by conversion.
pub(crate) fn is_whole<'r>(ctx: &mut Ctx<'_, 'r>, part: &Value<'r>) -> Elab<'r, bool> {
    let whole = lus_core::check::tokens::whole(ctx.cx())?;
    crate::call::converts_as_is(ctx, part, &whole)
}

/// Whether a content is `.Uninitialized`.
pub(crate) fn is_uninit<'r>(ctx: &Ctx<'_, 'r>, content: &Value<'r>) -> Elab<'r, bool> {
    let uninit = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentUninitialized);
    Ok(matches!(ctx.force(content)?, Value::Ctor(id, ..) if Some(id) == uninit))
}

/// What a full content holds: `v` of `.Initialized(v)`.
pub(crate) fn held_value<'r>(
    ctx: &Ctx<'_, 'r>,
    content: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let init = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized);
    Ok(match ctx.force(content)? {
        Value::Ctor(id, args, ..) if Some(id) == init => args.get(1).cloned(),
        _ => None,
    })
}

/// LUS4006: a cell that holds a value used once would drop it.
fn cannot_die<'r>(
    ctx: &mut Ctx<'_, 'r>,
    loc: Loc,
    text: &str,
    ty: &Value<'r>,
    how: &str,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::CELL_CANNOT_DIE,
            loc,
            format!("`{text}` holds a `{shown}`: it cannot be {how}"),
        )
        .with_data("cell", Data::str(text))
        .with_data("type", Data::str(shown)),
    )
}

// ---- paths -----------------------------------------------------------------------

/// What a path of the source is, read without elaborating it.
enum Probe<'r> {
    /// It names a cell in memory.
    Cell,
    /// It is a value: with what it is and its type, when both are read off
    /// the locals.
    Value(Option<(Value<'r>, Value<'r>)>),
}

fn probe<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, rec: u32) -> Elab<'r, Probe<'r>> {
    if rec >= crate::path::MAX_PATH {
        return Ok(Probe::Value(None));
    }
    if let Some(InFront::Part(level, ty)) = ctx.in_front(expr) {
        return Ok(Probe::Value(Some((Value::var(level), ty))));
    }
    let next = rec.saturating_add(1);
    Ok(match ctx.expr(expr) {
        Expr::Name(name) => {
            if cell_of_name(ctx, expr).is_some() {
                return Ok(Probe::Cell);
            }
            let local = ctx
                .lookup_local(name.sym)
                .and_then(|at| ctx.local(at))
                .cloned();
            match local {
                Some(local) => match &local.kind {
                    LocalKind::Bound => Probe::Value(Some((Value::var(local.level), local.ty))),
                    LocalKind::Defined(value) => Probe::Value(Some((*value, local.ty))),
                    _ => Probe::Value(None),
                },
                None => Probe::Value(top_address(ctx, expr)),
            }
        }
        Expr::Deref(_) => Probe::Cell,
        Expr::Index { base, .. } => match probe(ctx, base, next)? {
            Probe::Cell => Probe::Cell,
            Probe::Value(Some((_, ty))) if pointee(ctx, &ty)?.is_some() => Probe::Cell,
            // An element of a constant is a cell of its value in static
            // data, read in place through its `Frozen` (`lang.md` 2.15).
            _ if ctx.position() != Position::Erased && in_any_constant(ctx, expr) => Probe::Cell,
            _ => Probe::Value(None),
        },
        Expr::Path { base, field } => {
            if crate::names::module_of(ctx, base)?.is_some() {
                return Ok(Probe::Value(top_address(ctx, expr)));
            }
            match probe(ctx, base, next)? {
                Probe::Cell => Probe::Cell,
                Probe::Value(Some((value, ty))) => {
                    if pointee(ctx, &ty)?.is_some() {
                        return Ok(Probe::Cell);
                    }
                    // On a some-type a step that names no parameter left
                    // out goes through to the value (`lang.md` 2.3).
                    let wanted = ctx.name(field.sym);
                    let (value, ty) = match crate::some::inner(ctx, &ty, &value)? {
                        Some(inner)
                            if inner.name != wanted
                                && !crate::some::left_out(ctx, &ty)?.contains(&wanted) =>
                        {
                            (
                                lus_core::eval::project(ctx.cx(), value, inner.number, inner.name)?,
                                inner.ty,
                            )
                        }
                        _ => (value, ty),
                    };
                    match crate::path::field_by_name(ctx, &ty, &value, field) {
                        Ok(found) => {
                            let value =
                                lus_core::eval::project(ctx.cx(), value, found.number, found.name)?;
                            Probe::Value(Some((value, found.ty)))
                        }
                        Err(_) => Probe::Value(None),
                    }
                }
                Probe::Value(None) => Probe::Value(None),
            }
        }
        _ => Probe::Value(None),
    })
}

/// Whether a path names a cell in memory: a local with an address, the
/// `.dereference` of an address, or a step that goes through a `Pointer`
/// (`lang.md` 2.10).
pub fn is_memory<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    addresses_are_values(ctx) && matches!(probe(ctx, expr, 0), Ok(Probe::Cell))
}

/// A place in memory: the address of its cell, and for an element of an
/// array the address of the array and the index.
#[derive(Clone)]
struct Place<'r> {
    /// The address: of the cell, or of the array when `index` is there.
    at: TermId,
    /// The type of that address.
    at_ty: Value<'r>,
    /// The type of the cell.
    cell: Value<'r>,
    /// The index of the cell in the array at `at`.
    index: Option<TermId>,
    /// The path, as a message writes it.
    text: String,
    /// Whether the cell is that of a field whose type names other fields
    /// (`lang.md` 2.10): its type is the some-type of the field, and what a
    /// read of it gives the program is the value of that some-type.
    of_field: bool,
}

/// What takes what a step of a path made, and gives the term of the rest.
type Then<'a, 'r, T> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>, T) -> Elab<'r, TermId>;

/// Where a path stands: in front of a statement, where a read is bound,
/// with the type of what follows; or where nothing is bound, and then only
/// an address is computed.
type Front<'a, 'r> = Option<&'a Value<'r>>;

/// The place a path names, given to `then`. Each read on the way, of an
/// address held in memory, is bound in front of what `then` makes.
fn with_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, Place<'r>>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let text = crate::path::text_of(ctx, expr);
    match ctx.expr(expr) {
        Expr::Name(_) => {
            let Some(cell) = cell_of_name(ctx, expr) else {
                return match constant_place(ctx, expr, text)? {
                    Some(place) => then(ctx, place),
                    None => Err(ElabError::Core(CoreError::BadId)),
                };
            };
            let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
            let at_ty = ref_of(ctx, cell.ty)?;
            then(
                ctx,
                Place {
                    at,
                    at_ty,
                    cell: cell.ty,
                    index: None,
                    text,
                    of_field: false,
                },
            )
        }
        Expr::Deref(base) => with_value(ctx, base, front, &mut |ctx, (at, at_ty)| {
            let Some(cell) = pointee(ctx, &at_ty)? else {
                return Err(points_to_nothing(ctx, base, expr, &at_ty));
            };
            then(
                ctx,
                Place {
                    at,
                    at_ty,
                    cell,
                    index: None,
                    text: text.clone(),
                    of_field: false,
                },
            )
        }),
        Expr::Path { base, field } => {
            if matches!(crate::names::module_of(ctx, base), Ok(Some(_))) {
                return match constant_place(ctx, expr, text)? {
                    Some(place) => then(ctx, place),
                    None => Err(ElabError::Core(CoreError::BadId)),
                };
            }
            // `p.dereference.x` is `p.x`, the same place: a warning whose fix
            // takes `.dereference` off (`lang.md` 2.10).
            let base = match ctx.expr(base) {
                Expr::Deref(pointer) => {
                    let path = crate::path::text_of(ctx, pointer);
                    let name = ctx.text(field.sym).to_string();
                    let whole = ctx
                        .ast()
                        .map_or(lus_diag::span::Span::empty(0), |ast| ast.expr_span(base));
                    let span = crate::path::deref_span(whole);
                    let step = lus_diag::span::Span::new(span.start.saturating_sub(1), span.end);
                    let loc = ctx.loc_of_span(step);
                    let written = ctx
                        .session()
                        .sources
                        .text(loc.file)
                        .get(step.start as usize..step.end as usize)
                        == Some(".dereference");
                    let mut diagnostic = Diagnostic::new(
                        codes::NO_SUCH_FIELD,
                        ctx.loc_of_span(span),
                        format!("write `{path}.{name}`: the step goes through the address"),
                    )
                    .with_data("name", Data::str("dereference"));
                    if written {
                        diagnostic = diagnostic.with_edit(loc, "");
                    }
                    ctx.spell(diagnostic);
                    pointer
                }
                _ => base,
            };
            with_base(ctx, base, front, &mut |ctx, place| {
                materialized(ctx, place, origin, front, &mut |ctx, place| {
                    // Where a token states the content of a cell of a
                    // some-type, its fields are at the parameters it states,
                    // as the cut gives them (`lang.md` 2.10).
                    let viewed = match is_some_type(ctx, &place.cell)? {
                        true => stated_view(ctx, place.at, origin, &mut |_, _| Ok(true))?,
                        false => None,
                    };
                    let place = match viewed {
                        Some((at, at_ty)) => {
                            let cell = pointee(ctx, &at_ty)?
                                .ok_or(ElabError::Core(CoreError::Malformed))?;
                            Place {
                                at,
                                at_ty,
                                cell,
                                of_field: false,
                                ..place
                            }
                        }
                        None => place,
                    };
                    let stand_in = Value::var(Lvl(u32::MAX));
                    // The cell of a some-type is the cell of its value: its
                    // fields are those of the value, and the core numbers
                    // them so (`lang.md` 2.10).
                    let record = match crate::some::inner(ctx, &place.cell, &stand_in)? {
                        Some(inner) => inner.ty,
                        None => place.cell,
                    };
                    // A variant is the record of the constructor its access
                    // states (`lang.md` 2.10).
                    if lus_core::check::tokens::variant(ctx.cx(), &record, 0)? {
                        let (at, at_ty, cell, of_field) =
                            arm_field(ctx, &place, &record, field, origin)?;
                        return then(
                            ctx,
                            Place {
                                at,
                                at_ty,
                                cell,
                                index: None,
                                text: text.clone(),
                                of_field,
                            },
                        );
                    }
                    let found = match crate::path::field_by_name(ctx, &record, &stand_in, field) {
                        Ok(found) => found,
                        Err(other) => {
                            return Err(crate::moves::field_outside(
                                ctx,
                                &place.cell,
                                (&place.text, field),
                                other,
                            ));
                        }
                    };
                    let depth = ctx.depth();
                    let cell = lus_core::check::tokens::cell_type(
                        ctx.cx_mut(),
                        depth,
                        &place.cell,
                        found.number,
                        None,
                        0,
                    )?
                    .ok_or(ElabError::Core(CoreError::Malformed))?;
                    let of_field = lus_core::check::tokens::names_others(
                        ctx.cx_mut(),
                        depth,
                        &place.cell,
                        found.number,
                        None,
                        0,
                    )?;
                    let form = Form::Field(place.at, found.number, found.name);
                    let form = ctx.cx_mut().store_mut().add_form(form);
                    let at = ctx.add(Term::Form(form), origin);
                    let at_ty = ref_of(ctx, cell)?;
                    let (at, at_ty, cell, of_field) = stated_field(
                        ctx,
                        (at, at_ty, cell, of_field),
                        (&place.cell, found.number, None),
                        origin,
                    )?;
                    then(
                        ctx,
                        Place {
                            at,
                            at_ty,
                            cell,
                            index: None,
                            text: text.clone(),
                            of_field,
                        },
                    )
                })
            })
        }
        Expr::Index { base, index } => with_base(ctx, base, front, &mut |ctx, place| {
            materialized(ctx, place, origin, front, &mut |ctx, place| {
                let Value::Array(parts) = ctx.force(&place.cell)? else {
                    let names = ctx.names();
                    let shown = ctx.show(&place.cell, &names);
                    return Err(ElabError::of(
                        Diagnostic::new(
                            codes::NO_SUCH_FIELD,
                            ctx.expr_loc(expr),
                            format!("this value has no cells to index: its type is `{shown}`"),
                        )
                        .with_data("type", Data::str(shown)),
                    ));
                };
                let word = index_type(ctx)?;
                let number = check(ctx, index, &word)?;
                then(
                    ctx,
                    Place {
                        at: place.at,
                        at_ty: place.at_ty,
                        cell: parts.0,
                        index: Some(number),
                        text: text.clone(),
                        of_field: false,
                    },
                )
            })
        }),
        _ => Err(ElabError::Core(CoreError::BadId)),
    }
}

/// The address of the field `field` of the constructor the access in scope
/// at `place` states, in a cell of the variant `variant` (`lang.md` 2.10):
/// the address, its type, the type of the cell of the field, and whether
/// that cell leaves other fields out. Where no token states one, the
/// constructor is the one of the branch around the path of a `match` on a
/// value of `variant`: the address names that field whatever the cell holds,
/// and grants nothing. LUS2011 where neither gives a constructor, or where
/// the constructor has no such field.
fn arm_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: &Place<'r>,
    variant: &Value<'r>,
    field: lus_syntax::ast::Ident,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>, Value<'r>, bool)> {
    let at = ctx.eval(place.at)?;
    let stated = match stated_constructor(ctx, &at, variant)? {
        Some(ctor) => Some(ctor),
        None => branch_constructor(ctx, variant)?,
    };
    let Some(ctor) = stated else {
        let names = ctx.names();
        let shown = ctx.show(variant, &names);
        let loc = ctx.loc_of_span(field.span);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::NO_SUCH_FIELD,
                loc,
                format!(
                    "`{}` holds a `{shown}`, of several constructors: `match {}` to reach a field",
                    place.text, place.text
                ),
            )
            .with_data("name", Data::str(ctx.text(field.sym).to_string()))
            .with_data("type", Data::str(shown)),
        ));
    };
    let wanted = ctx.name(field.sym);
    let binders = ctx
        .cx()
        .signature()
        .ctor(ctor)
        .and_then(|decl| ctx.cx().store().telescope(decl.own_fields))
        .ok_or(ElabError::Core(CoreError::BadId))?
        .to_vec();
    let Some(number) = binders.iter().position(|binder| binder.name == wanted) else {
        let fields: Vec<String> = binders
            .iter()
            .map(|binder| ctx.text_of(binder.name))
            .collect();
        return Err(crate::path::no_such_field(ctx, field, variant, &fields));
    };
    let number = u32::try_from(number).map_err(|_| ElabError::Core(CoreError::TooDeep))?;
    let depth = ctx.depth();
    let cell = lus_core::check::tokens::cell_type(
        ctx.cx_mut(),
        depth,
        &place.cell,
        number,
        Some(ctor),
        0,
    )?
    .ok_or(ElabError::Core(CoreError::Malformed))?;
    let of_field = lus_core::check::tokens::names_others(
        ctx.cx_mut(),
        depth,
        &place.cell,
        number,
        Some(ctor),
        0,
    )?;
    let form = Form::Arm(place.at, ctor, number);
    let place_form = form;
    if let Ok(Err(refused)) = form_judged(ctx, place_form) {
        let loc = ctx.loc_of_span(field.span);
        return Err(no_place(loc, refused.text()));
    }
    let form = ctx.cx_mut().store_mut().add_form(form);
    let address = ctx.add(Term::Form(form), origin);
    let at_ty = ref_of(ctx, cell)?;
    stated_field(
        ctx,
        (address, at_ty, cell, of_field),
        (&place.cell, number, Some(ctor)),
        origin,
    )
}

/// The constructor of the innermost branch in scope of a `match` on a value
/// of the variant `variant` (`lang.md` 2.10): the right side of its
/// hypothesis `Equal(v, .C(fields))`, a local the branch brought into scope.
fn branch_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    variant: &Value<'r>,
) -> Elab<'r, Option<lus_term::ids::CtorId>> {
    let (Some(eq), Value::TypeCon(of, ..)) = (
        ctx.cx()
            .signature()
            .builtins()
            .type_con(Known::PreludeEqual),
        ctx.force(variant)?,
    ) else {
        return Ok(None);
    };
    for at in (0..ctx.locals_len()).rev() {
        let Some(local) = ctx.local(at) else {
            continue;
        };
        if !matches!(
            local.anonymous,
            Some(Anonymous::Branch(_) | Anonymous::Refined(_))
        ) {
            continue;
        }
        let ty = local.ty;
        let Value::TypeCon(id, args, ..) = ctx.force(&ty)? else {
            continue;
        };
        let [of_ty, _, right] = args.as_ref() else {
            continue;
        };
        if id != eq {
            continue;
        }
        let Value::Ctor(ctor, ..) = ctx.force(right)? else {
            continue;
        };
        let of_variant = ctx
            .cx()
            .signature()
            .ctor(ctor)
            .is_some_and(|decl| decl.type_con == of);
        if of_variant && crate::call::converts_as_is(ctx, of_ty, variant)? {
            return Ok(Some(ctor));
        }
    }
    Ok(None)
}

/// A field whose type names erased fields only is at the values a token in
/// scope states of its cell (`lang.md` 2.10): its address is viewed at the
/// type that token gives, which the cut of the record or the variant left at
/// the values its content had, and the field is no some-type there. With no
/// such token, or where the field names a field in the program, the field
/// stays as it came: the address of a cell of the some-type. `of` is the
/// record's cell, the field's number and the constructor of a variant.
fn stated_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    field: (TermId, Value<'r>, Value<'r>, bool),
    of: (&Value<'r>, u32, Option<lus_term::ids::CtorId>),
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>, Value<'r>, bool)> {
    let (at, at_ty, cell, of_field) = field;
    if !of_field {
        return Ok((at, at_ty, cell, of_field));
    }
    let (record, number, arm) = of;
    let locals = ctx.scope_locals();
    if !lus_core::check::tokens::names_erased_only(ctx.cx_mut(), &locals, record, number, arm, 0)? {
        return Ok((at, at_ty, cell, of_field));
    }
    match stated_view(ctx, at, origin, &mut |_, _| Ok(true))? {
        Some((viewed, ty)) => {
            let cell = pointee(ctx, &ty)?.ok_or(ElabError::Core(CoreError::Malformed))?;
            Ok((viewed, ty, cell, false))
        }
        None => Ok((at, at_ty, cell, of_field)),
    }
}

/// The access a `match` on an address reads the tag through (`lang.md`
/// 2.6): the unused access in scope at `at`, with nothing taken, and the
/// value its content `.Initialized(v)` holds. Where the access is inside a token
/// around it, or its content is no constructor, the move that brings it out
/// or opens it is asked first, as a read asks it (4.6), and the statement
/// is read again under it. With no access at `at`, the shell a cut left
/// there is read, where its content is `.Initialized(v)` and it holds the tag
/// (`lang.md` 2.10), before any move. LUS4018 where neither is at `at`.
pub(crate) fn place_of_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    cell: &Value<'r>,
    origin: Origin,
) -> Elab<'r, (crate::tokens::Unused<'r>, Value<'r>)> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(init), Some(part_ty)) = (
        builtins.global(Known::MemoryAccess),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.type_con(Known::MemoryPart),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [held_cell, address, content, _] = args.as_slice() else {
            continue;
        };
        if !crate::call::converts_as_is(ctx, address, at)? {
            continue;
        }
        if let Value::Ctor(id, parts, ..) = ctx.force(content)?
            && id == init
            && let [_, value] = parts.as_ref()
        {
            return Ok((token, *value));
        }
        if opening(ctx, held_cell, content, origin)?.is_some() {
            let loc = ctx.loc(origin);
            return Err(ElabError::Move(Box::new(crate::moves::Move {
                kind: crate::moves::Kind::OpenContent {
                    token: crate::moves::Token::of(&token),
                },
                at: origin,
                binder: "the match".to_string(),
                otherwise: Diagnostic::new(
                    codes::CELL_NOT_FULL,
                    loc,
                    "the cell is not known to hold a value".to_string(),
                ),
            })));
        }
        let names = ctx.names();
        let shown = ctx.show(content, &names);
        return Err(ElabError::of(Diagnostic::new(
            codes::CELL_NOT_FULL,
            ctx.loc(origin),
            format!(
                "a `match` on an address reads the value its cell holds, and it holds `{shown}`"
            ),
        )));
    }
    // No access at the address: the shell of its cut keeps the tag, and
    // nothing need be mended to read it (`lang.md` 2.10).
    let shell = through_shell(ctx, at, cell, origin)?;
    let refused = match shell {
        Some(Ok(found)) => return Ok(found),
        Some(Err(refused)) => Some(refused),
        None => None,
    };
    // Otherwise the move that brings an access out of a token around it, as
    // for any request (`lang.md` 4.6).
    let (_, value) = ctx.fresh_meta(cell, origin)?;
    let part_ty =
        lus_core::make::type_con_value(ctx.cx(), part_ty, ctx.cx().region().run(Vec::new()));
    let (_, part) = ctx.fresh_meta(&part_ty, origin)?;
    let content =
        lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![*cell, value]));
    let asked = applied(ctx, access, vec![*cell, *at, content, part])?;
    let loc = ctx.loc(origin);
    let names = ctx.names();
    let place = ctx.show(at, &names);
    // A shell that keeps no tag says why where no move brings an access.
    let otherwise = refused.unwrap_or_else(|| {
        Diagnostic::new(
            codes::NO_ACCESS_HERE,
            loc,
            format!(
                "a `match` on `{place}` reads the tag of its cell, and there is no access to it here"
            ),
        )
    });
    let checkpoint = ctx.checkpoint();
    let request = crate::tokens::request_here(ctx, "the match", &asked, &[], origin)?;
    let held = crate::tokens::unused(ctx)?;
    let moved = pieces(ctx, &request, &asked, &held, &otherwise);
    ctx.rewind(checkpoint);
    match moved {
        Err(made) => Err(made),
        Ok(()) => Err(ElabError::of(otherwise)),
    }
}

/// The shell in scope at `at` that a `match` on the address reads the tag
/// through (`lang.md` 2.10), with the value its content `.Initialized(v)` holds.
/// `None` where no shell is at `at`. LUS4018, reported where no move brings
/// an access either, where the shell is there and gives no tag: its content
/// is no `.Initialized`, so it states no constructor, or the layout of the cell
/// keeps the tag where the shell holds no byte.
fn through_shell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    cell: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Result<(crate::tokens::Unused<'r>, Value<'r>), Diagnostic>>> {
    let Some(shell) = ctx.cx().signature().builtins().global(Known::MemoryShell) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, shell, SHELL_ARITY)? else {
            continue;
        };
        let [_, address, content, ..] = args.as_slice() else {
            continue;
        };
        if !crate::call::converts_as_is(ctx, address, at)? {
            continue;
        }
        let names = ctx.names();
        let place = ctx.show(at, &names);
        let Some(value) = held_value(ctx, content)? else {
            let shown = ctx.show(content, &names);
            return Ok(Some(Err(Diagnostic::new(
                codes::NO_ACCESS_HERE,
                ctx.loc(origin),
                format!(
                    "a `match` on `{place}` reads the tag of its cell, and there is no access \
                     to it here: the shell `{}` holds `{shown}`, which is no `.Initialized`, so it \
                     says nothing of the tag",
                    token.text
                ),
            )
            .with_data("content", Data::str(shown)))));
        };
        let types = ctx.types_in_scope();
        if !lus_core::check::tokens::shell_keeps_tag(
            ctx.cx(),
            lus_core::class::Locals::Types(&types),
            cell,
        )? {
            let shown = ctx.show(cell, &names);
            let laid =
                lus_core::layout::laid(ctx.cx(), lus_core::class::Locals::Types(&types), cell)?;
            let why = match laid {
                // The tag shape keeps the tag in bytes of its own, so the
                // hint names the width that holds the constructors
                // (`lang.md` 2.2, 5).
                Some(lus_core::layout::Laid::Niche(records, ..)) => {
                    let former = match ctx.force(cell)? {
                        Value::TypeCon(id, ..) => {
                            ctx.cx().signature().type_con(id).map(|decl| decl.name)
                        }
                        _ => None,
                    };
                    let former = former.map_or_else(|| shown.clone(), |name| ctx.text_of(name));
                    let width = match lus_core::layout::smallest_tag(records.len()) {
                        1 => "u8",
                        2 => "u16",
                        4 => "u32",
                        _ => "u64",
                    };
                    format!(
                        "`{shown}` keeps its tag in a field; add `#[tagged({width})]` to `{former}`"
                    )
                }
                Some(_) => format!("the layout of `{shown}` keeps no tag the shell holds"),
                None => format!(
                    "the layout of `{shown}` is not known here, and may keep the tag in the \
                     address a field holds"
                ),
            };
            return Ok(Some(Err(Diagnostic::new(
                codes::NO_ACCESS_HERE,
                ctx.loc(origin),
                format!(
                    "a `match` on `{place}` reads the tag of its cell, and there is no access \
                     to it here: the shell `{}` holds no byte of the tag: {why}",
                    token.text
                ),
            )
            .with_data("type", Data::str(shown)))));
        }
        return Ok(Some(Ok((token, value))));
    }
    Ok(None)
}

/// The constructor of a variant that the token in scope at `at` states, with
/// nothing taken: the access to the cell, or the shell its cut left, whose
/// content is `.Initialized` of a constructor applied, or which keeps one
/// beside an empty content (`lang.md` 2.10).
pub(crate) fn stated_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    variant: &Value<'r>,
) -> Elab<'r, Option<lus_term::ids::CtorId>> {
    let builtins = *ctx.cx().signature().builtins();
    // An access has four arguments, and a shell six.
    for (known, arity) in [(Known::MemoryAccess, 4), (Known::MemoryShell, SHELL_ARITY)] {
        let Some(former) = builtins.global(known) else {
            continue;
        };
        let Some(held) = crate::tokens::token_at(ctx, Former::Global(former), at, Origin::CHECKER)?
        else {
            continue;
        };
        let Some(args) = arguments_of(ctx, &held, former, arity)? else {
            continue;
        };
        let Some(content) = args.get(2) else {
            continue;
        };
        // A shell made by a write that left fields empty keeps its
        // constructor beside `.Uninitialized` (`lang.md` 2.10).
        let kept = match args.get(5) {
            Some(kept) => lus_core::check::tokens::kept_arm(ctx.cx(), variant, kept, 0)?,
            None => None,
        };
        if let Some(Some(ctor)) =
            lus_core::check::tokens::stated_arm(ctx.cx(), variant, (content, kept), 0)?
        {
            return Ok(Some(ctor));
        }
    }
    Ok(None)
}

/// LUS2011: `.dereference` on what is no address.
fn points_to_nothing<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base: ExprId,
    deref: ExprId,
    ty: &Value<'r>,
) -> ElabError<'r> {
    let span = crate::path::deref_span(
        ctx.ast()
            .map_or(lus_diag::span::Span::empty(0), |ast| ast.expr_span(deref)),
    );
    let path = crate::path::text_of(ctx, base);
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            ctx.loc_of_span(span),
            format!("`{path}` points to nothing: its type is `{shown}`"),
        )
        .with_data("name", Data::str("dereference"))
        .with_data("type", Data::str(shown)),
    )
}

/// The value of an expression: a read when it names a cell in memory, and
/// the expression as it is otherwise.
fn with_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, (TermId, Value<'r>)>,
) -> Elab<'r, TermId> {
    if !is_memory(ctx, expr) {
        let made = infer(ctx, expr)?;
        return then(ctx, made);
    }
    let origin = ctx.origin_of_expr(expr);
    with_place(ctx, expr, front, &mut |ctx, place| {
        with_read(ctx, place, origin, front, &mut |ctx, (level, ty)| {
            let term = var(ctx, level, origin)?;
            then(ctx, (term, ty))
        })
    })
}

/// The place the base of a step names: the cell a `Pointer` points to, at any
/// depth. A `Pointer` held in memory is read on the way (`lang.md` 2.10).
fn with_base<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base: ExprId,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, Place<'r>>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(base);
    if is_memory(ctx, base)
        || constant_of(ctx, base).is_some()
        || in_constant(ctx, base).is_some()
        || is_local_constant(ctx, base)
        || in_local_constant(ctx, base).is_some()
    {
        return with_place(ctx, base, front, &mut |ctx, place| {
            through(ctx, place, origin, front, &mut *then)
        });
    }
    let text = crate::path::text_of(ctx, base);
    let (at, at_ty) = infer(ctx, base)?;
    let Some(cell) = pointee(ctx, &at_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let place = Place {
        at,
        at_ty,
        cell,
        index: None,
        text,
        of_field: false,
    };
    through(ctx, place, origin, front, then)
}

/// A place whose cell holds an address is gone through: the address is
/// read, and the place is the cell it points to.
fn through<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: Place<'r>,
    origin: Origin,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, Place<'r>>,
) -> Elab<'r, TermId> {
    // The cell of a field whose type names other fields holds the address
    // with those fields in front of it, a some-type (`lang.md` 2.10).
    let stand_in = Value::var(Lvl(u32::MAX));
    let held = match crate::some::inner(ctx, &place.cell, &stand_in)? {
        Some(inner) => inner.ty,
        None => place.cell,
    };
    if pointee(ctx, &held)?.is_none() {
        return then(ctx, place);
    }
    let text = place.text.clone();
    with_read(ctx, place, origin, front, &mut |ctx, (level, ty)| {
        let got = var(ctx, level, origin)?;
        let (at, at_ty) = match crate::some::inner(ctx, &ty, &Value::var(level))? {
            Some(inner) => (
                ctx.add(Term::Proj(got, inner.number, inner.name), origin),
                inner.ty,
            ),
            None => (got, ty),
        };
        let Some(cell) = pointee(ctx, &at_ty)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let place = Place {
            at,
            at_ty,
            cell,
            index: None,
            text: text.clone(),
            of_field: false,
        };
        through(ctx, place, origin, front, &mut *then)
    })
}

/// A place with an address of its own: an element of an array is given the
/// address `index` of `memory.lus` makes, bound in front with the equation
/// it gives (`lang.md` 2.10).
fn materialized<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: Place<'r>,
    origin: Origin,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, Place<'r>>,
) -> Elab<'r, TermId> {
    let Some(number) = place.index else {
        return then(ctx, place);
    };
    if let Some(place) = static_element(ctx, &place, number)? {
        return then(ctx, place);
    }
    let Some(expected) = front else {
        let place = erased_element(ctx, &place, number, origin)?;
        return then(ctx, place);
    };
    let index = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryIndex)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let word = index_type(ctx)?;
    let floor = ctx.request_floor();
    let made = apply_named(
        ctx,
        index,
        &[
            ("at", Entry::Term(place.at, place.at_ty)),
            ("i", Entry::Term(number, word)),
        ],
        origin,
        "index",
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    let name = ctx.made_name(&format!("{}.pointer", place.text));
    let at_ty = ref_of(ctx, place.cell)?;
    with_tuple(
        ctx,
        (made.term, made.result),
        name,
        origin,
        expected,
        None,
        &mut |ctx, levels| {
            let Some(level) = levels.first().copied() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let at = var(ctx, level, origin)?;
            then(
                ctx,
                Place {
                    at,
                    at_ty,
                    cell: place.cell,
                    index: None,
                    text: place.text.clone(),
                    of_field: false,
                },
            )
        },
    )
}

/// The address of an element where nothing binds a call of `index`: in an
/// erased position, `buffer[i].pointer` in a type. It is `at_cell(at, natural(i))`,
/// the name a cut gives the cell (`lang.md` 2.10), so a token is found at it
/// as at any cell. The bound `x[i].pointer` owes is decided here (`lang.md`
/// 3.1); `at_cell` takes no proof, so the term keeps none. In code a
/// statement binds `index` in front (`lang.md` 2.7), so code never gets
/// here.
fn erased_element<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: &Place<'r>,
    number: TermId,
    origin: Origin,
) -> Elab<'r, Place<'r>> {
    if ctx.position() != Position::Erased {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(at_cell), Some(lt)) = (
        builtins.global(Known::MemoryAtCell),
        builtins.global(Known::PreludeNaturalLess),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(array) = pointee(ctx, &place.at_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Value::Array(parts) = ctx.force(&array)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let word = index_type(ctx)?;
    let index = ctx.eval(number)?;
    let Some(index) = lus_core::integer::nat_of(ctx.cx(), &word, &index, 0)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let goal = applied(ctx, lt, vec![index, parts.1])?;
    match ctx.ask(&goal, origin)? {
        Asked::Proved(_) => {}
        Asked::Waits(_) => {
            ctx.hole(&goal, origin)?;
        }
        Asked::Refuted(error) => {
            let loc = ctx.loc(origin);
            return Err(ElabError::of(crate::holes::diagnostic(loc, &error)));
        }
    }
    let at = ctx.eval(place.at)?;
    let made = applied(ctx, at_cell, vec![parts.0, parts.1, at, index])?;
    Ok(Place {
        at: ctx.quote(&made)?,
        at_ty: ref_of(ctx, place.cell)?,
        cell: place.cell,
        index: None,
        text: place.text.clone(),
        of_field: false,
    })
}

/// The element of an array inside a top-level address at a closed index
/// (`lang.md` 2.15): its address is a value form, `at_cell` of the address
/// of the array and the number, and nothing is bound. `None` for any other
/// element.
fn static_element<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: &Place<'r>,
    number: TermId,
) -> Elab<'r, Option<Place<'r>>> {
    let Some(at_cell) = ctx.cx().signature().builtins().global(Known::MemoryAtCell) else {
        return Ok(None);
    };
    if !lus_core::check::closed::is_static_address(ctx.cx(), place.at) {
        return Ok(None);
    }
    let word = index_type(ctx)?;
    let index = ctx.eval(number)?;
    let Some(index) = lus_core::integer::nat_of(ctx.cx(), &word, &index, 0)? else {
        return Ok(None);
    };
    let Value::Nat(number) = ctx.force(&index)? else {
        return Ok(None);
    };
    let Some(array) = pointee(ctx, &place.at_ty)? else {
        return Ok(None);
    };
    let Value::Array(parts) = ctx.force(&array)? else {
        return Ok(None);
    };
    // The index is inside the array, as `index` of `memory.lus` owes
    // (`lang.md` 2.10): one that is not is left to the call of `index`,
    // which refuses it.
    match ctx.force(&parts.1)? {
        Value::Nat(count) if number < count => {}
        _ => return Ok(None),
    }
    let index = Value::Nat(number);
    let at = ctx.eval(place.at)?;
    let made = applied(ctx, at_cell, vec![parts.0, parts.1, at, index])?;
    let at = ctx.quote(&made)?;
    let at_ty = ref_of(ctx, place.cell)?;
    Ok(Some(Place {
        at,
        at_ty,
        cell: place.cell,
        index: None,
        text: place.text.clone(),
        of_field: false,
    }))
}

/// Binds what a call gives, a tuple, in front of what `then` makes, and
/// takes it apart: each field is a local of its own, so a token among them
/// is in scope with no name and a fact is a hypothesis (`lang.md` 2.7).
/// `expected` is the type of what follows. `labels` are what a message
/// writes each field as, where the names of the fields do not say it.
///
/// What follows may ask a move of the checker on a token that came into
/// scope here (`lang.md` 4.6): it is written right after the fields, in
/// front of what follows.
pub(crate) fn with_tuple<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (value, ty): (TermId, Value<'r>),
    name: Name,
    origin: Origin,
    expected: &Value<'r>,
    labels: Option<&[String]>,
    then: Then<'_, 'r, Vec<Lvl>>,
) -> Elab<'r, TermId> {
    let here = ctx.locals_len();
    let quiet = crate::facts::take_quiet(ctx);
    let made: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let at = ctx.loc(origin);
        let ty_term = ctx.quote(&ty)?;
        let bound = ctx.push_bound(None, name, ty, None);
        let scrutinee = var(ctx, bound, origin)?;
        // The motive stands under one binder, the tuple, and says nothing
        // about it.
        let motive_name = ctx.no_name();
        let before = ctx.locals_len();
        ctx.push_bound(None, motive_name, ty, None);
        let motive = ctx.quote(expected);
        ctx.truncate_locals(before);
        let motive = motive?;
        let Value::TupleTy(fields, _) = ctx.force(&ty)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let list = ctx
            .cx()
            .store()
            .telescope(fields.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        // The fields are the tuple from here on: it is taken apart.
        crate::tokens::taken_apart(ctx, bound, &[], at);
        let text = ctx.text_of(name);
        let mut env = fields.env;
        let mut names = Vec::with_capacity(list.len());
        let mut values = Vec::with_capacity(list.len());
        let mut levels = Vec::with_capacity(list.len());
        for (number, binder) in list.iter().enumerate() {
            let field_ty = ctx.eval_in(&env, binder.ty)?;
            let field = ctx.text_of(binder.name);
            let field_name = match labels.and_then(|labels| labels.get(number)) {
                Some(label) => ctx.made_name(label),
                None => ctx.made_name(&format!("{text}.{field}")),
            };
            let level = ctx.push_bound(None, field_name, field_ty, Some(binder.mark_shim()));
            ctx.set_anonymous(Anonymous::Operator {
                field: binder.name,
                at,
            });
            env = env.push(ctx.cx().region(), Value::var(level));
            values.push(Value::var(level));
            names.push(field_name);
            levels.push(level);
        }
        let hypotheses = match ctx
            .cx()
            .signature()
            .builtins()
            .type_con(Known::PreludeEqual)
        {
            Some(eq) => {
                let tuple = Value::Tuple(
                    Lazy::ready(ctx.cx().region(), ty),
                    ctx.cx().region().run(values),
                );
                let args = vec![ty, Value::var(bound), tuple];
                let equation =
                    lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(args));
                let term = ctx.quote(&equation)?;
                let hidden = ctx.no_name();
                ctx.push_bound(None, hidden, equation, Some(Mark::Erased));
                vec![Binder::new(hidden, term, Written::Ghost, false)]
            }
            None => Vec::new(),
        };
        // What holds of a token that came into scope here is stated right
        // after the fields (`lang.md` 4.6). A call that states a fact gives
        // the token back as a new local, which what follows is given.
        let rest = match quiet {
            true => crate::moves::retried(ctx, expected, &mut |ctx| then(ctx, levels.clone()))?,
            false => {
                crate::facts::stated_of(ctx, origin, expected, &levels, &mut |ctx, levels| {
                    crate::moves::retried(ctx, expected, &mut |ctx| then(ctx, levels.to_vec()))
                })?
            }
        };
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        let branches = ctx.cx_mut().store_mut().add_branches(&[BranchData {
            trace: lus_term::term::Range::empty(),
            ctor: None,
            names,
            hypotheses,
            body: rest,
        }]);
        let id = ctx.cx_mut().store_mut().add_match(MatchData {
            omitted: lus_term::term::Range::empty(),
            scrutinee,
            type_con: None,
            motive_name,
            motive,
            branches,
            default: None,
            place: None,
            of: None,
            respects: None,
        });
        let taken = ctx.add(Term::Match(id), origin);
        Ok(binding(
            ctx,
            name,
            ty_term,
            Written::None,
            value,
            taken,
            origin,
        ))
    })(ctx);
    ctx.truncate_locals(here);
    made
}

// ---- reads and writes --------------------------------------------------------------

/// A read of a place, bound in front of what `then` makes, which is given
/// the local that holds the value and its type (`lang.md` 2.10): a call of
/// `read` at a type of class `free` and of `move_out` at any other, and of
/// their forms at an index. The access is a request of that call.
///
/// The equation the read gives is taken apart where the value is bound, so
/// the value is the content read, by conversion.
fn with_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    place: Place<'r>,
    origin: Origin,
    front: Front<'_, 'r>,
    then: Then<'_, 'r, (Lvl, Value<'r>)>,
) -> Elab<'r, TermId> {
    // Where nothing is bound, a path only computes an address. In an erased
    // position it goes through no `Pointer` held in memory (`lang.md` 2.10).
    let Some(expected) = front else {
        return Err(match ctx.position() {
            Position::Erased => through_an_address(ctx.loc(origin), place.text),
            _ => unbound_read(),
        });
    };
    let builtins = *ctx.cx().signature().builtins();
    let copies = crate::roles::class_here(ctx, &place.cell)? == Class4::Many;
    let (global, name) = match (copies, place.index.is_some()) {
        (true, false) => (builtins.global(Known::MemoryRead), "read"),
        (false, false) => (builtins.global(Known::MemoryMoveOut), "move_out"),
        (true, true) => (builtins.global(Known::MemoryReadAt), "read_at"),
        (false, true) => (builtins.global(Known::MemoryMoveOutAt), "move_out_at"),
    };
    let global = global.ok_or(ElabError::Core(CoreError::BadId))?;
    let mut entries = vec![("at", Entry::Term(place.at, place.at_ty))];
    if let Some(number) = place.index {
        entries.push(("i", Entry::Term(number, index_type(ctx)?)));
    }
    let floor = ctx.request_floor();
    ctx.memory().asking = Some(place.text.clone());
    let made = apply_named(ctx, global, &entries, origin, name)
        .and_then(|made| crate::tokens::settle_statement(ctx, floor).map(|()| made));
    ctx.memory().asking = None;
    let made = made?;
    full(ctx, &made, &place.text, origin)?;
    let loc = ctx.loc(origin);
    let bound = ctx.made_name(&place.text);
    let cell = place.cell;
    let text = place.text.clone();
    let of_field = place.of_field;
    // The steps are taken where the read stands, before what it gives is
    // in scope: what they find says nothing of the value read.
    let known = match place.index.is_some() {
        true => content_at_index(ctx, &made, origin)?,
        false => None,
    };
    let term = made.term;
    let result = made.result;
    with_tuple(
        ctx,
        (term, result),
        bound,
        origin,
        expected,
        None,
        &mut |ctx, levels| {
            let [got, same, access] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            if !copies {
                ctx.memory().moved.push((*access, loc));
            }
            let (got, same) = (*got, *same);
            let mut rest = |ctx: &mut Ctx<'_, 'r>| {
                knowing(
                    ctx,
                    same,
                    &text,
                    origin,
                    expected,
                    &mut |ctx| match of_field {
                        true => value_read(ctx, (got, &cell), &text, origin, &mut *then),
                        false => then(ctx, (got, cell)),
                    },
                )
            };
            match &known {
                Some(known) => known_at_index(ctx, known, (got, same), origin, expected, &mut rest),
                None => rest(ctx),
            }
        },
    )
}

/// What the steps of `lang.md` 3.1 say the content at the index of a read
/// is: the type of the cells, the content as the read writes it, the value
/// it holds, and the proof that it is `.Initialized` of that value.
struct KnownAt<'r> {
    elem: Value<'r>,
    held: Value<'r>,
    value: Value<'r>,
    steps: Value<'r>,
}

/// The content at the index of a read at an index, brought to a
/// constructor by the steps of `lang.md` 3.1. `None` where it is a
/// constructor as it stands, or the steps reach none.
fn content_at_index<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Applied<'r>,
    origin: Origin,
) -> Elab<'r, Option<KnownAt<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(names) = lus_decide::contents::ContentNames::from_builtins(&builtins) else {
        return Ok(None);
    };
    // The content is read off what the read asks to be full, so it is the
    // one the equation of the read names, as the signature writes it.
    let Some((_, goal)) = made.argument(ctx, "full") else {
        return Ok(None);
    };
    let Some((elem, held)) = lus_decide::full::full_goal(ctx.cx(), &goal)? else {
        return Ok(None);
    };
    if matches!(ctx.force(&held)?, Value::Ctor(..)) {
        return Ok(None);
    }
    let mut facts = hypotheses_in_scope(ctx)?;
    facts.extend(length_of_cells(ctx, made, origin)?);
    let found = {
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let mut scope = lus_decide::contents::Scope::new(cx, &names, levels, &mut locals, &facts)?
            .made_by(crate::holes::made_hypotheses);
        lus_decide::contents::full_content(cx, &mut scope, &held)?
    };
    let Some((value, steps)) = found else {
        return Ok(None);
    };
    let steps = ctx.eval(steps)?;
    Ok(Some(KnownAt {
        elem,
        held,
        value,
        steps,
    }))
}

/// Reading is knowing at an index (`lang.md` 2.10): the content at `i` is
/// brought to a constructor by the steps of `lang.md` 3.1, and the value
/// read is what that constructor holds. The equation the read gives, at the
/// local `same`, is joined with the one the steps prove, in front of what
/// `rest` makes: `.Initialized(got)` is then `.Initialized(v)`, which `rest` takes apart.
fn known_at_index<'r>(
    ctx: &mut Ctx<'_, 'r>,
    known: &KnownAt<'r>,
    (got, same): (Lvl, Lvl),
    origin: Origin,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(trans), Some(init), Some(content)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeTransitivity),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return rest(ctx);
    };
    // trans(Content(T), .Initialized(got), content, .Initialized(v), same, steps)
    let elem = known.elem;
    let content_ty =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![elem]));
    let read = lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![elem, Value::var(got)]),
    );
    let value = lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![elem, known.value]),
    );
    let mut terms = Vec::with_capacity(6);
    for part in [&content_ty, &read, &known.held, &value] {
        terms.push(ctx.quote(part)?);
    }
    terms.push(var(ctx, same, origin)?);
    terms.push(ctx.quote(&known.steps)?);
    let head = ctx.add_mention(lus_core::make::Head::Global(trans), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let joined = ctx.add(Term::App(head, range), origin);
    let joined_ty = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![content_ty, read, value]),
    );
    let ty = ctx.quote(&joined_ty)?;
    let here = ctx.locals_len();
    let defs = ctx.cx().def_count();
    let name = ctx.no_name();
    let level = ctx.push_bound(None, name, joined_ty, Some(Mark::Erased));
    // The value read is the value the steps found, as they wrote it: the
    // pattern below teaches the same, and would write it unfolded.
    if ctx.cx().def(got).is_none() {
        ctx.cx_mut().push_def_ahead(got, known.value);
    }
    let body = knowing(ctx, level, "", origin, expected, rest);
    ctx.cx_mut().truncate_defs(defs);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty,
        Written::Ghost,
        joined,
        body?,
        origin,
    ))
}

/// What a read of the cell of a field whose type names other fields gives
/// the program (`lang.md` 2.10): the cell holds a some-type, and the field
/// is the value of it, bound in front of what `then` makes. Its type names
/// what the cell held of the fields it leaves out.
fn value_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (got, cell): (Lvl, &Value<'r>),
    text: &str,
    origin: Origin,
    then: Then<'_, 'r, (Lvl, Value<'r>)>,
) -> Elab<'r, TermId> {
    let Some(inner) = crate::some::inner(ctx, cell, &Value::var(got))? else {
        return then(ctx, (got, *cell));
    };
    let base = var(ctx, got, origin)?;
    let term = ctx.add(Term::Proj(base, inner.number, inner.name), origin);
    let value = ctx.eval(term)?;
    let ty = ctx.quote(&inner.ty)?;
    let here = ctx.locals_len();
    let name = ctx.made_name(text);
    let level = ctx.push_defined(None, name, inner.ty, value);
    let body = then(ctx, (level, inner.ty));
    ctx.truncate_locals(here);
    Ok(binding(ctx, name, ty, Written::None, term, body?, origin))
}

/// The proof of `Filled(T, value)` that a full content owes of the value it
/// holds (`lang.md` 3.1): every cell of every array in it is full. It is
/// decided where the read stands, and LUS4005 names what is not known to be
/// full. A goal that waits for an unknown is a hole, decided when the
/// unknown is.
fn filled_proof<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    value: &Value<'r>,
    text: &str,
    origin: Origin,
) -> Elab<'r, TermId> {
    let Some(filled) = ctx.cx().signature().builtins().global(Known::PreludeFilled) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let goal = applied(ctx, filled, vec![*cell, *value])?;
    match ctx.ask(&goal, origin)? {
        crate::holes::Asked::Proved(proof) => Ok(proof),
        crate::holes::Asked::Waits(_) => Ok(ctx.hole(&goal, origin)?.0),
        crate::holes::Asked::Refuted(error) => {
            let loc = ctx.loc(origin);
            let mut found = crate::holes::diagnostic(loc, &error);
            found.message = format!("`{text}` is not known to be full: {}", found.message);
            Err(ElabError::of(found.with_data("path", Data::str(text))))
        }
    }
}

/// Whether a type is `Full(content)` of the prelude.
pub(crate) fn is_full<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let full = ctx.cx().signature().builtins().type_con(Known::PreludeFull);
    Ok(matches!(ctx.force(ty)?, Value::TypeCon(id, ..) if Some(id) == full))
}

/// Decides the `Full` proof of each call of the source that left it out and
/// whose content is known now that its tokens are found (`lang.md` 3.1).
pub(crate) fn pending_full<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    for (made, origin) in ctx.take_pending_full() {
        let Some((unknown, goal)) = made.argument(ctx, "full") else {
            continue;
        };
        if !matches!(ctx.force(&unknown)?, Value::Flex(..)) {
            continue;
        }
        if !crate::equal_types::is_known(ctx, &goal)? {
            ctx.note_pending_full(made, origin);
            continue;
        }
        let text = match made.argument(ctx, "at") {
            Some((at, _)) => {
                let names = ctx.names();
                format!("{}.dereference", ctx.show(&at, &names))
            }
            None => "the cell".to_string(),
        };
        full(ctx, &made, &text, origin)?;
    }
    Ok(())
}

/// The proof that the cell a read asks is full, which the steps of the
/// contents decide where the read stands (`lang.md` 3.1). A cell that is
/// `.Uninitialized`, or that nothing says holds a value, is LUS4005.
fn full<'r>(ctx: &mut Ctx<'_, 'r>, made: &Applied<'r>, text: &str, origin: Origin) -> Elab<'r, ()> {
    let Some((unknown, goal)) = made.argument(ctx, "full") else {
        return Ok(());
    };
    // A content that is `.Initialized(v)` is full by its one constructor, where
    // every cell of every array in `v` is (`lang.md` 3.1).
    if let Value::TypeCon(_, args, ..) = ctx.force(&goal)?
        && let [cell, content] = args.as_ref()
        && let Some(value) = held_value(ctx, content)?
        && let Some(full_of) = ctx.cx().signature().builtins().ctor(Known::PreludeFullFull)
    {
        let (cell, content) = (*cell, *content);
        let _ = content;
        let filled = filled_proof(ctx, &cell, &value, text, origin)?;
        let filled = ctx.eval(filled)?;
        let proof = lus_core::make::ctor_value(
            ctx.cx(),
            full_of,
            ctx.cx().region().run(vec![cell, value, filled]),
        );
        return ctx.unify(origin, &proof, &unknown);
    }
    let content = match ctx.force(&goal)? {
        Value::TypeCon(_, args, ..) => match args.as_ref() {
            [_, content] => Some(*content),
            _ => None,
        },
        _ => None,
    };
    let names = lus_decide::contents::ContentNames::from_builtins(ctx.cx().signature().builtins());
    let (found, limit, failed, reached) = match names {
        Some(names) => {
            let mut facts = hypotheses_in_scope(ctx)?;
            facts.extend(length_of_cells(ctx, made, origin)?);
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            let mut scope =
                lus_decide::contents::Scope::new(cx, &names, levels, &mut locals, &facts)?
                    .made_by(crate::holes::made_hypotheses);
            let found = lus_decide::full::decide(cx, &mut scope, &goal)?;
            let failed = scope.failed_side().map(<[(Value, Value, bool)]>::to_vec);
            // Where the steps of the contents stop, which the error names.
            let reached = match (&found, &content) {
                (None, Some(content)) => {
                    Some(lus_decide::contents::normalize(cx, &mut scope, content)?)
                }
                _ => None,
            };
            let limit = scope.limit().map(<[(Value, Value)]>::to_vec);
            (found, limit, failed, reached)
        }
        None => (None, None, None, None),
    };
    if let Some(found) = found {
        let filled = filled_proof(ctx, &found.ty, &found.value, text, origin)?;
        if let Some(proof) = lus_decide::full::proof(ctx.cx_mut(), &found, Some(filled))? {
            let proof = ctx.eval(proof)?;
            return ctx.unify(origin, &proof, &unknown);
        }
    }
    // A split may give each side `.Initialized` of a value of its own: the cell is
    // full when each value is filled, and the read gives no one value
    // (`lang.md` 3.1).
    if let Some(proof) = full_by_sides(ctx, made, &goal, origin)? {
        return ctx.unify(origin, &proof, &unknown);
    }
    if let Some(proof) = full_in_hand(ctx, &goal, origin, true)? {
        return ctx.unify(origin, &proof, &unknown);
    }
    if let Some(pairs) = limit {
        return Err(split_too_often(ctx, &goal, &pairs, origin));
    }
    if let Some(cases) = failed {
        return Err(side_not_full(ctx, text, &cases, origin)?);
    }
    let loc = ctx.loc(origin);
    let empty = match made.argument(ctx, "content") {
        Some((content, _)) => is_uninit(ctx, &content)?,
        // At an index, the content is the one of the cell there, as far as
        // the steps take it.
        None => match reached
            .as_ref()
            .map(|normal| &normal.term)
            .or(content.as_ref())
        {
            Some(content) => is_uninit(ctx, content)?,
            None => false,
        },
    };
    // The access that answered says where it was emptied.
    let since = made.argument(ctx, "access").and_then(|(access, _)| {
        let Ok(Value::Rigid(Head::Var(level), _)) = ctx.force(&access) else {
            return None;
        };
        let state = ctx.memory_now();
        state
            .moved
            .iter()
            .find(|(moved, _)| *moved == level)
            .map(|(_, at)| crate::hypotheses::line_of(ctx, *at))
    });
    let side = match &content {
        Some(content) => side_not_full_by_case(ctx, content)?,
        None => None,
    };
    let stuck = match (&side, &reached) {
        (None, Some(reached)) => stuck_content(ctx, reached)?,
        _ => None,
    };
    let message = match (empty, since, &side, &stuck) {
        (_, Some(line), _, _) => {
            format!("`{text}` is uninit since line {line}, where it was moved")
        }
        (_, None, Some(side), _) => format!(
            "`{text}` is not known to be full where `{}` is `{}`: the content there is `{}`",
            side.scrutinee, side.case, side.content
        ),
        (_, None, None, Some(StuckContent::On { content, on })) => format!(
            "`{text}` is not known to be full: its content `{content}` is stuck on `{on}`, which no step of the contents reads"
        ),
        (
            _,
            None,
            None,
            Some(StuckContent::Condition {
                content,
                lemma,
                condition,
            }),
        ) => format!(
            "`{text}` is not known to be full: its content `{content}` takes the step `{lemma}` only where `{condition}`, which is not proved"
        ),
        (true, None, None, None) => format!("`{text}` is uninit: nothing was written to it"),
        (false, None, None, None) => format!("`{text}` is not known to be full"),
    };
    let mut diagnostic =
        Diagnostic::new(codes::CELL_NOT_FULL, loc, message).with_data("path", Data::str(text));
    if let Some(side) = side {
        diagnostic = diagnostic
            .with_data("stuck_on", Data::str(side.scrutinee))
            .with_data("case", Data::str(side.case))
            .with_data("content", Data::str(side.content));
    }
    match stuck {
        Some(StuckContent::On { content, on }) => {
            diagnostic = diagnostic
                .with_data("stuck_on", Data::str(on))
                .with_data("content", Data::str(content));
        }
        Some(StuckContent::Condition {
            content,
            lemma,
            condition,
        }) => {
            diagnostic = diagnostic
                .with_data("step", Data::str(lemma))
                .with_data("condition", Data::str(condition))
                .with_data("content", Data::str(content));
        }
        None => {}
    }
    Err(ElabError::of(diagnostic))
}

/// The proof of the goal `Full(T, content)` where the steps of the contents
/// split on an equality of indices and each side holds `.Initialized` of a value of
/// its own (`lang.md` 3.1): `Filled` of each value is decided here, and the
/// proof is the `match` of the split. `None` where a side gives no `.Initialized`
/// or its value is not known to be filled.
fn full_by_sides<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Applied<'r>,
    goal: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(names), Some(filled)) = (
        lus_decide::contents::ContentNames::from_builtins(&builtins),
        builtins.global(Known::PreludeFilled),
    ) else {
        return Ok(None);
    };
    let mut facts = hypotheses_in_scope(ctx)?;
    facts.extend(length_of_cells(ctx, made, origin)?);
    let sides = {
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let mut scope = lus_decide::contents::Scope::new(cx, &names, levels, &mut locals, &facts)?
            .made_by(crate::holes::made_hypotheses);
        lus_decide::full::side_values(cx, &mut scope, goal)?
    };
    let Some((ty, values)) = sides else {
        return Ok(None);
    };
    let mut proofs = Vec::with_capacity(values.len());
    for value in &values {
        let asked = applied(ctx, filled, vec![ty, *value])?;
        let Asked::Proved(proof) = ctx.ask_quietly(&asked, origin)? else {
            return Ok(None);
        };
        proofs.push(ctx.eval(proof)?);
    }
    let proof = {
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let mut scope = lus_decide::contents::Scope::new(cx, &names, levels, &mut locals, &facts)?
            .made_by(crate::holes::made_hypotheses);
        lus_decide::full::by_sides(cx, &mut scope, goal, &proofs)?
    };
    proof.map(|proof| ctx.eval(proof)).transpose()
}

/// The proof that a cell of a filled array is full, where the steps of the
/// contents give no constructor: an array in hand at an index that is not
/// known (`lang.md` 2.10, 3.1). Every cell of a value in hand is full, so
/// `content_of_filled_cells_is_full` of the prelude takes the proof of `Filled` of the array,
/// `held` of it among others, and the bound of the index. `None` where the
/// content is no cell of a list whose type is an array, or where either
/// premise is not decided.
///
/// `wait` lets a goal that waits on an unknown be a hole; without it such a
/// goal gives no proof.
fn full_in_hand<'r>(
    ctx: &mut Ctx<'_, 'r>,
    goal: &Value<'r>,
    origin: Origin,
    wait: bool,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (
        Some(full),
        Some(filled_at),
        Some(content_at),
        Some(content_type),
        Some(filled),
        Some(lt),
        Some(length),
    ) = (
        builtins.type_con(Known::PreludeFull),
        builtins.global(Known::PreludeContentOfFilledCellsIsFull),
        builtins.global(Known::PreludeContentAt),
        builtins.type_con(Known::PreludeContent),
        builtins.global(Known::PreludeFilled),
        builtins.global(Known::PreludeNaturalLess),
        builtins.global(Known::PreludeLength),
    )
    else {
        return Ok(None);
    };
    let Value::TypeCon(id, args, ..) = ctx.force(goal)? else {
        return Ok(None);
    };
    let [_, content] = args.as_ref() else {
        return Ok(None);
    };
    if id != full {
        return Ok(None);
    }
    // `content_at` is a definition, so the content is read as it is written.
    let folded =
        lus_core::eval::force_at_with(ctx.cx(), *content, 0, lus_core::eval::Unfolding::No)?;
    let (head, spine) = match &folded {
        Value::Rigid(Head::Global(head, ..), spine)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(head, ..), spine, _) => (*head, spine),
        _ => return Ok(None),
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [elem, cells, at] = args.as_ref() else {
        return Ok(None);
    };
    if head != content_at {
        return Ok(None);
    }
    // A list given for an array carries the proof of its length, and is the
    // list wherever it is read (`lang.md` 2.10): the steps of 3.1 read the
    // list. `Filled` is asked at the type of the array, which `held` names.
    // A constant is read by its name, a value in hand, and not unfolded.
    let cells = &lus_core::eval::force_at_with(ctx.cx(), *cells, 0, lus_core::eval::Unfolding::No)?;
    let Some(array) = type_of_value(ctx, cells) else {
        return Ok(None);
    };
    if !matches!(ctx.force(&array)?, Value::Array(_)) {
        return Ok(None);
    }
    // A goal that waits on an unknown, as one under the measure of a loop
    // that is found at the end does, is a hole decided at the end of the
    // definition.
    let owed = |ctx: &mut Ctx<'_, 'r>, goal: &Value<'r>| -> Elab<'r, Option<TermId>> {
        Ok(match ctx.ask_quietly(goal, origin)? {
            Asked::Proved(proof) => Some(proof),
            Asked::Waits(_) if wait => Some(ctx.hole(goal, origin)?.0),
            Asked::Waits(_) | Asked::Refuted(_) => None,
        })
    };
    let all_goal = applied(ctx, filled, vec![array, *cells])?;
    let Some(all) = owed(ctx, &all_goal)? else {
        return Ok(None);
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content_type, ctx.cx().region().run(vec![*elem]));
    let count = applied(ctx, length, vec![cell, *cells])?;
    let inside_goal = applied(ctx, lt, vec![*at, count])?;
    let Some(inside) = owed(ctx, &inside_goal)? else {
        return Ok(None);
    };
    let mut terms = Vec::with_capacity(5);
    for part in [elem, cells, at] {
        terms.push(ctx.quote(part)?);
    }
    terms.extend([all, inside]);
    let head = ctx.add_mention(lus_core::make::Head::Global(filled_at), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let proof = ctx.add(Term::App(head, range), origin);
    Ok(Some(ctx.eval(proof)?))
}

/// The proof that a content of a cell of `cell`, no constructor, is full,
/// which `full_content_is_initialized_filled_value` of the prelude takes apart to bring it to `.Initialized` of a
/// value (`lang.md` 4.6). The steps of 3.1 are tried first, with `Filled`
/// of the value they reach; then a cell of an array in hand. `None` for a
/// constructor, and where neither is decided now: nothing waits on an
/// unknown here.
pub(crate) fn opening<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    if matches!(ctx.force(content)?, Value::Ctor(..))
        || !crate::equal_types::is_known(ctx, cell)?
        || !crate::equal_types::is_known(ctx, content)?
    {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(full), Some(filled)) = (
        builtins.type_con(Known::PreludeFull),
        builtins.global(Known::PreludeFilled),
    ) else {
        return Ok(None);
    };
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        full,
        ctx.cx().region().run(vec![*cell, *content]),
    );
    // A fact in scope that the content is full says it as it stands
    // (`lang.md` 4.6).
    let depth = ctx.depth();
    let stated: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .filter(|local| matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_)))
        .map(|local| (local.level, local.ty))
        .collect();
    for (level, ty) in stated.into_iter().rev() {
        if crate::call::converts_as_is(ctx, &ty, &goal)?
            && let Some(ix) = level.to_index(depth)
        {
            return Ok(Some(ctx.add(Term::Var(ix), origin)));
        }
    }
    if let Some(names) = lus_decide::contents::ContentNames::from_builtins(&builtins) {
        let facts = hypotheses_in_scope(ctx)?;
        let found = {
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            let mut scope =
                lus_decide::contents::Scope::new(cx, &names, levels, &mut locals, &facts)?
                    .made_by(crate::holes::made_hypotheses);
            lus_decide::full::decide(cx, &mut scope, &goal)?
        };
        if let Some(found) = found {
            let filled_goal = applied(ctx, filled, vec![found.ty, found.value])?;
            if let Asked::Proved(filled) = ctx.ask_quietly(&filled_goal, origin)?
                && let Some(proof) = lus_decide::full::proof(ctx.cx_mut(), &found, Some(filled))?
            {
                return Ok(Some(proof));
            }
            return Ok(None);
        }
    }
    match full_in_hand(ctx, &goal, origin, false)? {
        Some(proof) => Ok(Some(ctx.quote(&proof)?)),
        None => Ok(None),
    }
}

/// A case of a split by case where a content is not full.
struct SideNotFull {
    /// The local the content is stuck on.
    scrutinee: String,
    /// The constructor of that case, as a pattern writes it.
    case: String,
    /// The content there.
    content: String,
}

/// Where a content is a `match` on a local, as the content a split by case
/// leaves is (`lang.md` 4.6), the first case whose content is no `.Initialized`.
/// The read asks `Full` of the content under each case, and that case is
/// where the goal fails: LUS4005 says what the content is stuck on
/// (`lang.md` 8).
///
/// The content is read as it is written. A call of a definition, as
/// `content_at(cells, i)`, unfolds to a `match` on its argument too, but no
/// split made that `match`, and its cases are no sides of the read: the
/// `.Nil` case of `cells` is one the length of the array may exclude.
fn side_not_full_by_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    content: &Value<'r>,
) -> Elab<'r, Option<SideNotFull>> {
    let Some(init) = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized)
    else {
        return Ok(None);
    };
    let written =
        lus_core::eval::force_at_with(ctx.cx(), *content, 0, lus_core::eval::Unfolding::No)?;
    let Value::Rigid(Head::Var(level), spine) = written else {
        return Ok(None);
    };
    let [Elim::Match(id, env)] = spine.as_slice() else {
        return Ok(None);
    };
    let data = ctx.cx().store().match_data(*id).ok_or(CoreError::BadId)?;
    let branches = ctx.cx().store().branches(data.branches).to_vec();
    let names = ctx.names();
    let depth = ctx.depth().0;
    for branch in branches {
        let Some(ctor) = branch.ctor else {
            return Ok(None);
        };
        let fields =
            lus_term::children::branch_fields(ctx.cx().store(), ctx.cx().signature(), &branch)?;
        let hypotheses = ctx.cx().store().telescope_len(branch.hypotheses);
        let mut under = *env;
        for at in 0..fields.saturating_add(hypotheses) {
            under = under.push(ctx.cx().region(), Value::var(Lvl(depth.saturating_add(at))));
        }
        let there = ctx.eval_in(&under, branch.body)?;
        if matches!(ctx.force(&there)?, Value::Ctor(found, ..) if found == init) {
            continue;
        }
        // A field of the case is no local here: the content that names one
        // is not shown.
        let shown = match crate::block::settled(ctx, &there, ctx.depth(), 0)? {
            _ if is_uninit(ctx, &there)? => ".Uninitialized".to_string(),
            Some(_) => ctx.show(&there, &names),
            None => "not known".to_string(),
        };
        let scrutinee = ctx.show(&Value::var(level), &names);
        let case = ctx
            .cx()
            .signature()
            .ctor(ctor)
            .map(|decl| format!(".{}", ctx.text_of(decl.name)))
            .unwrap_or_default();
        return Ok(Some(SideNotFull {
            scrutinee,
            case,
            content: shown,
        }));
    }
    Ok(None)
}

/// Why the steps of the contents took a read no further (`lang.md` 3.1),
/// which the row of LUS4005 asks (`lang.md` 8).
enum StuckContent {
    /// The array read has no head a step reads: a binder, a path, or a
    /// value stuck on one. `content_at(cells, i)` with `cells` a binder.
    On {
        /// The read, as far as the steps took it.
        content: String,
        /// The array it is stuck on.
        on: String,
    },
    /// The step at the head of the array asks a condition 3.1 did not
    /// prove: a read of an `append` that is not known to be on either side.
    Condition {
        /// The read, as far as the steps took it.
        content: String,
        /// The lemma of the step.
        lemma: &'static str,
        /// What it asks.
        condition: String,
    },
}

/// What the error says of the first read the steps did not take, when the
/// content still holds one.
fn stuck_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    reached: &Normal<'r>,
) -> Elab<'r, Option<StuckContent>> {
    let Some(blocked) = &reached.blocked else {
        return Ok(None);
    };
    let names = ctx.names();
    let content = ctx.show(&reached.term, &names);
    Ok(Some(match blocked.as_ref() {
        Blocked::List(list) => StuckContent::On {
            content,
            on: ctx.show(list, &names),
        },
        Blocked::Condition(lemma, condition) => StuckContent::Condition {
            content,
            lemma: lemma.name(),
            condition: ctx.show(condition, &names),
        },
    }))
}

/// LUS4008: a read that split on two indices, and a side of the split
/// whose content gives no constructor (`lang.md` 3.1): the side, and the
/// numbers of 3.1 that put the read on it.
fn side_not_full<'r>(
    ctx: &mut Ctx<'_, 'r>,
    text: &str,
    cases: &[(Value<'r>, Value<'r>, bool)],
    origin: Origin,
) -> Elab<'r, ElabError<'r>> {
    let names = ctx.names();
    let mut sides = Vec::with_capacity(cases.len());
    for (left, right, holds) in cases {
        let (left, right) = (ctx.show(left, &names), ctx.show(right, &names));
        let relation = if *holds { "=" } else { "!=" };
        sides.push(format!("{left} {relation} {right}"));
    }
    let side = sides.join(", ");
    // A counterexample of the other relation is a point of this side.
    let builtins = *ctx.cx().signature().builtins();
    let mut counterexample = None;
    if let (Some((left, right, holds)), Some(eq), Some(nat), Some(not)) = (
        cases.last(),
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeNot),
    ) {
        let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
        let same = lus_core::make::type_con_value(
            ctx.cx(),
            eq,
            ctx.cx().region().run(vec![nat, *left, *right]),
        );
        let other = match holds {
            true => applied(ctx, not, vec![same])?,
            false => same,
        };
        if let Asked::Refuted(failed) = ctx.ask(&other, origin)? {
            counterexample = failed.data.iter().find_map(|(name, data)| match data {
                Data::Map(numbers) if *name == "counterexample" => Some(
                    numbers
                        .iter()
                        .filter_map(|(atom, number)| match number {
                            Data::Str(number) => Some(format!("`{atom} = {number}`")),
                            _ => None,
                        })
                        .collect::<Vec<String>>()
                        .join(", "),
                ),
                _ => None,
            });
        }
    }
    let message = match &counterexample {
        Some(found) => format!(
            "`{text}` is not known to be full where `{side}`: the indices may be there, {found}"
        ),
        None => format!("`{text}` is not known to be full where `{side}`"),
    };
    let mut diagnostic = Diagnostic::new(
        codes::INDICES_NEITHER_EQUAL_NOR_APART,
        ctx.loc(origin),
        message,
    )
    .with_data("path", Data::str(text))
    .with_data("side", Data::str(side));
    if let Some(found) = counterexample {
        diagnostic = diagnostic.with_data("counterexample", Data::str(found));
    }
    Ok(ElabError::of(diagnostic))
}

/// LUS9006: a read whose content takes more splits on an undecided
/// equality of two indices than the checker makes (`lang.md` 3.1).
fn split_too_often<'r>(
    ctx: &mut Ctx<'_, 'r>,
    goal: &Value<'r>,
    pairs: &[(Value<'r>, Value<'r>)],
    origin: Origin,
) -> ElabError<'r> {
    let names = ctx.names();
    let goal = ctx.show(goal, &names);
    let mut indices = Vec::with_capacity(pairs.len());
    for (left, right) in pairs {
        let (left, right) = (ctx.show(left, &names), ctx.show(right, &names));
        indices.push(format!("{left} = {right}"));
    }
    let last = indices.last().cloned().unwrap_or_default();
    ElabError::of(
        Diagnostic::new(
            codes::TERM_TOO_DEEP,
            ctx.loc(origin),
            format!(
                "the splits of this read on two indices spent the work the checker gives a \
                 definition: I do not know whether `{last}`; a lemma or a test that decides it \
                 removes a split"
            ),
        )
        .with_data("goal", Data::str(goal))
        .with_data(
            "indices",
            Data::List(indices.iter().map(Data::str).collect()),
        ),
    )
}

/// What the checker knows of the content of the array a read at an index
/// goes through (`lang.md` 2.10): it is as many cells as the array has,
/// by `array_length` of `memory.lus`. It is the fact a step over that content
/// asks its bounds under.
fn length_of_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Applied<'r>,
    origin: Origin,
) -> Elab<'r, Vec<(TermId, Value<'r>)>> {
    let Some(array_len) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeArrayLength)
    else {
        return Ok(Vec::new());
    };
    let mut args = Vec::with_capacity(3);
    for name in ["T", "n", "cells"] {
        match made.argument(ctx, name) {
            Some((value, _)) => args.push(value),
            None => return Ok(Vec::new()),
        }
    }
    let mut terms = Vec::with_capacity(args.len());
    for value in &args {
        // An argument that is still an unknown says nothing yet.
        if !crate::equal_types::is_known(ctx, value)? {
            return Ok(Vec::new());
        }
        terms.push(ctx.quote(value)?);
    }
    let head = ctx.add_mention(lus_core::make::Head::Global(array_len), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let call = ctx.add(Term::App(head, range), origin);
    let mut calls = vec![call];
    // A write leaves `update` in the content, and a list with one cell
    // written is as long as it was: `update_keeps_length` of the prelude says so
    // of each write, down to the content the writes started from.
    let builtins = *ctx.cx().signature().builtins();
    if let (Some(update), Some(length_update), [elem, _, cells]) = (
        builtins.global(Known::PreludeUpdate),
        builtins.global(Known::PreludeUpdateKeepsLength),
        args.as_slice(),
    ) {
        let mut current = *cells;
        for _ in 0..crate::path::MAX_PATH {
            // `update` is a definition: its call is read as it is written.
            let folded =
                lus_core::eval::force_at_with(ctx.cx(), current, 0, lus_core::eval::Unfolding::No)?;
            let (id, spine) = match &folded {
                Value::Rigid(Head::Global(id, ..), spine) => (*id, spine),
                Value::Unfold(lus_core::value::UnfoldHead::Global(id, ..), spine, _) => {
                    (*id, spine)
                }
                _ => break,
            };
            let [Elim::App(written)] = spine.as_slice() else {
                break;
            };
            let [_, base, index, value] = written.as_ref() else {
                break;
            };
            if id != update {
                break;
            }
            let mut terms = Vec::with_capacity(4);
            for part in [elem, base, index, value] {
                terms.push(ctx.quote(part)?);
            }
            let head = ctx.add_mention(lus_core::make::Head::Global(length_update), origin);
            let range = ctx.cx_mut().store_mut().add_terms(&terms);
            calls.push(ctx.add(Term::App(head, range), origin));
            current = *base;
        }
    }
    let mut facts = Vec::with_capacity(calls.len());
    for call in calls {
        let mut locals = ctx.scope_locals();
        let (cx, levels) = ctx.core_mut();
        let ty = lus_core::check::typing::type_of(cx, levels, &mut locals, call)?;
        facts.push((call, ty));
    }
    Ok(facts)
}

/// Every local whose type is a goal form of `lang.md` section 3, as its
/// variable and that type: the hypotheses the steps of the contents ask
/// their conditions under, an order between two numbers among them.
fn hypotheses_in_scope<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<(TermId, Value<'r>)>> {
    let depth = ctx.depth();
    let locals: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .filter(|local| matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_)))
        // What the checker states of a token speaks of an address and of a
        // layout (`lang.md` 4.6), and no step of the contents asks of those.
        .filter(|local| !matches!(local.anonymous, Some(Anonymous::Token(_))))
        .map(|local| (local.level, local.ty))
        .collect();
    let mut facts = Vec::new();
    for (level, ty) in locals {
        let Some(ix) = level.to_index(depth) else {
            continue;
        };
        let term = ctx.add(Term::Var(ix), Origin::CHECKER);
        facts_of(ctx, (term, &Value::var(level), &ty), 0, &mut facts)?;
    }
    Ok(facts)
}

/// The facts one value of the scope holds: itself when its type is a goal
/// form, and else the facts of its fields, read as deep as the hypotheses
/// of a hole are (`lang.md` 3.1): a bound in `a: (i: u64, ok: NaturalLess(natural(i),
/// 4))` is `a.ok`.
fn facts_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (term, value, ty): (TermId, &Value<'r>, &Value<'r>),
    depth: u32,
    facts: &mut Vec<(TermId, Value<'r>)>,
) -> Elab<'r, ()> {
    // The type is asked as it is written: `Not` is a definition that gives a
    // function type, and forced it is no goal form, so `Not(Equal(i, j))` would
    // not tell a read over a write at `i` that the indices differ.
    if crate::holes::goal_kind(ctx.cx(), ty, 0).is_some() {
        facts.push((term, *ty));
        return Ok(());
    }
    let forced = ctx.force(ty)?;
    // A tuple type nests as deep as it is written, so the walk ends; the
    // checker's depth is the only bound.
    if depth >= lus_term::error::MAX_DEPTH {
        return Err(CoreError::TooDeep.into());
    }
    let names: Vec<Name> = match &forced {
        Value::TupleTy(closure, _) => ctx
            .cx()
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.name)
            .collect(),
        _ => return Ok(()),
    };
    for (number, name) in names.into_iter().enumerate() {
        let number = u32::try_from(number).map_err(|_| CoreError::Malformed)?;
        let Ok((_, field_ty)) = typing::field_type(ctx.cx(), value, &forced, number) else {
            continue;
        };
        let field = lus_core::eval::project(ctx.cx(), *value, number, name)?;
        let at = ctx.add(Term::Proj(term, number, name), Origin::CHECKER);
        facts_of(ctx, (at, &field, &field_ty), depth.saturating_add(1), facts)?;
    }
    Ok(())
}

/// Reading is knowing (`lang.md` 2.10): the equation a read gives, at the
/// local `same`, is taken apart as `.Reflexivity = same;` is, around what `then`
/// makes.
fn knowing<'r>(
    ctx: &mut Ctx<'_, 'r>,
    same: Lvl,
    text: &str,
    origin: Origin,
    expected: &Value<'r>,
    then: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(ty) = ctx.local_at(same).map(|local| local.ty) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let eq = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual);
    let refl = match ctx.force(&ty)? {
        Value::TypeCon(id, ..) if Some(id) == eq => {
            ctx.cx()
                .signature()
                .type_con(id)
                .and_then(|decl| match decl.ctors.as_slice() {
                    [only] => Some(*only),
                    _ => None,
                })
        }
        _ => None,
    };
    let Some(refl) = refl else {
        return then(ctx);
    };
    let term = var(ctx, same, origin)?;
    crate::matching::open_token(ctx, (term, &ty, text), refl, origin, expected, then)
}

/// `mutable path = e;` where the path names a cell in memory (`lang.md` 2.10):
/// a call of `write` over `.Uninitialized`, and over a content of class `free` a call
/// of `forget` in front of it, since such a content needs nothing to end;
/// and their forms at an index, bound around the rest of the block. A write
/// over a full content of class `linear` would drop it (LUS4006). `None` when
/// the target is no cell in memory.
pub fn write_statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    target: ExprId,
    value: ExprId,
    origin: Origin,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, Option<TermId>> {
    if !is_memory(ctx, target) {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let access = builtins
        .global(Known::MemoryAccess)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    with_place(ctx, target, Some(expected), &mut |ctx, place| {
        let copies = crate::roles::class_here(ctx, &place.cell)? == Class4::Many;
        // What the access in scope says the cell holds chooses the call:
        // `write` over `.Uninitialized`, and `forget` first over a content of
        // class `free`. At an index it is the cell of the array at it.
        let at = ctx.eval(place.at)?;
        let held = match crate::tokens::token_at(ctx, Former::Global(access), &at, origin)? {
            Some(held) => arguments_of(ctx, &held, access, 4)?,
            None => None,
        };
        let content = held.and_then(|args| args.get(2).cloned());
        let index = match place.index {
            Some(index) => Some((ctx.eval(index)?, index, index_type(ctx)?)),
            None => None,
        };
        // The calls are bound one inside the other, so each argument is
        // written at the depth of its call.
        let write = Write {
            at,
            at_term: place.at,
            at_ty: place.at_ty,
            cell: place.cell,
            index,
            depth: ctx.depth(),
            value,
            text: place.text.clone(),
            origin,
        };
        let Some((index, _, _)) = &write.index else {
            // A cell whose bytes are held, whole or as pieces, is written
            // over them: a write reads no byte, so they are forgotten,
            // whatever they are (`lang.md` 4.6).
            let over_bytes = match &content {
                None => crate::moves::bytes_held(ctx, &place.cell, &write.at)?,
                Some(_) => false,
            };
            let empty = match &content {
                Some(content) => is_uninit(ctx, content)?,
                None => !copies || over_bytes,
            };
            let full = match &content {
                Some(content) => held_value(ctx, content)?.is_some(),
                None => false,
            };
            if full && !copies {
                let loc = ctx.expr_loc(target);
                return Err(cannot_die(ctx, loc, &place.text, &place.cell, "dropped"));
            }
            // A constructor with fields left `.Uninitialized` is started in
            // the empty cell and its other fields written in place
            // (`lang.md` 2.10).
            let starts = leaves_cells_empty(ctx, value);
            if empty {
                return match starts {
                    true => write.start(ctx, expected, rest),
                    false => write.write(ctx, rest),
                };
            }
            let forget = builtins.global(Known::MemoryForget);
            let entries = [write.at_entry(ctx)?];
            let name = (origin, "forget", write.text.as_str());
            return bound_call(ctx, forget, &entries, name, &mut |ctx| match starts {
                true => write.start(ctx, expected, &mut *rest),
                false => write.write(ctx, &mut *rest),
            })
            .map(|(term, _)| term);
        };
        if leaves_cells_empty(ctx, value) {
            return Err(empty_field_at_an_index(ctx, value, &write.text));
        }
        let nat_i = index_nat(ctx, index, &builtins)?;
        let held = match &content {
            Some(content) => held_at_index(ctx, &place.cell, content, &nat_i)?,
            None => None,
        };
        let empty = match &held {
            Some(held) => is_uninit(ctx, held)?,
            None => !copies,
        };
        if empty || !copies {
            return write
                .write_at(ctx, &mut |ctx, _, _| rest(ctx))
                .map(|(term, _)| term);
        }
        write.forget_at_then_write_at(ctx, &builtins, nat_i, rest)
    })
    .map(Some)
}

/// The fields a write that leaves fields `.Uninitialized` gives values to,
/// after `Begin` (`lang.md` 2.10): by their number among the fields of
/// `ctor`, with their names and what is written.
struct Field<'w, 'r> {
    /// The write of the whole cell.
    write: &'w Write<'r>,
    /// The constructor started.
    ctor: lus_term::ids::CtorId,
    /// Whether the cell is a variant, whose fields are those of `ctor`.
    variant: bool,
    /// The fields written, in the order of the source.
    given: &'w [(u32, Name, ExprId)],
}

impl<'r> Field<'_, 'r> {
    /// Writes the field `at` of `given` and the ones after it, each bound
    /// around the next, then what `rest` makes.
    fn fill(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        at: usize,
        expected: &Value<'r>,
        rest: Rest<'_, 'r>,
    ) -> Elab<'r, TermId> {
        let Some((number, name, value)) = self.given.get(at).copied() else {
            return rest(ctx);
        };
        let write = self.write;
        let base = write.here(ctx, write.at_term)?;
        let form = match self.variant {
            true => Form::Arm(base, self.ctor, number),
            false => Form::Field(base, number, name),
        };
        let form = ctx.cx_mut().store_mut().add_form(form);
        let field_at = ctx.add(Term::Form(form), write.origin);
        let field_value = ctx.eval(field_at)?;
        let access = ctx
            .cx()
            .signature()
            .builtins()
            .global(Known::MemoryAccess)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let held =
            crate::tokens::token_at(ctx, Former::Global(access), &field_value, write.origin)?;
        let Some(cell) = held
            .map(|held| arguments_of(ctx, &held, access, 4))
            .transpose()?
            .flatten()
            .and_then(|args| args.first().copied())
        else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let field = Write {
            at: field_value,
            at_term: field_at,
            at_ty: ref_of(ctx, cell)?,
            cell,
            index: None,
            depth: ctx.depth(),
            value,
            text: format!("{}.{}", write.text, ctx.text_of(name)),
            origin: write.origin,
        };
        let mut next =
            |ctx: &mut Ctx<'_, 'r>| self.fill(ctx, at.saturating_add(1), expected, &mut *rest);
        match leaves_cells_empty(ctx, value) {
            true => field.start(ctx, expected, &mut next),
            false => field.write(ctx, &mut next),
        }
    }
}

/// Whether `value` writes a constructor with a field `.Uninitialized`, at
/// any depth of the constructors written: a write that leaves those cells
/// empty (`lang.md` 2.10).
pub(crate) fn leaves_cells_empty<'r>(ctx: &Ctx<'_, 'r>, value: ExprId) -> bool {
    let Expr::Call { head, args } = ctx.expr(value) else {
        return false;
    };
    if !matches!(ctx.expr(head), Expr::Ctor(_)) {
        return false;
    }
    ctx.args(args)
        .iter()
        .any(|arg| is_uninit_expr(ctx, arg.value) || leaves_cells_empty(ctx, arg.value))
}

/// Whether an expression is `.Uninitialized` alone.
fn is_uninit_expr<'r>(ctx: &Ctx<'_, 'r>, value: ExprId) -> bool {
    matches!(ctx.expr(value), Expr::Ctor(name) if ctx.text(name.sym) == "Uninitialized")
}

/// Why a constructor is not started in a cell: the error of the refusal of
/// `Begin` (`lang.md` 2.10).
fn not_started<'r>(
    refused: lus_core::check::tokens::Refused,
    text: &str,
    loc: Loc,
) -> ElabError<'r> {
    use lus_core::check::tokens::Refused;
    let (code, why) = match refused {
        Refused::NotWhole => (
            codes::ACCESS_NOT_WHOLE,
            format!(
                "a write that leaves fields `.Uninitialized` asks the whole access to `{text}`, part 1"
            ),
        ),
        Refused::NotVisible => (
            codes::OPENED_OUTSIDE_ITS_MODULE,
            format!(
                "the constructor written into `{text}` is not visible here, so its fields are not reached"
            ),
        ),
        _ => (
            codes::NO_ACCESS_HERE,
            format!(
                "the constructor written into `{text}` is not started in its cell: {}",
                refused.text()
            ),
        ),
    };
    ElabError::of(Diagnostic::new(code, loc, why))
}

/// A write at an index stores a whole value: a field `.Uninitialized` stands
/// in a write of a cell a path names (`lang.md` 2.10).
fn empty_field_at_an_index<'r>(ctx: &Ctx<'_, 'r>, value: ExprId, text: &str) -> ElabError<'r> {
    ElabError::of(Diagnostic::new(
        codes::ERASED_DEFINITION_USED_AT_RUNTIME,
        ctx.expr_loc(value),
        format!(
            "`{text}` is a cell of an array, written whole: a field is left `.Uninitialized` in a write of a cell that a path names"
        ),
    ))
}

/// A write the checker writes for `mutable path = e;`. The address and the
/// index are the terms the path gave, written as they are at each call, so
/// what runs computes the address as the path does: each call is bound
/// inside the one before it, and the terms are shifted under those
/// bindings.
struct Write<'r> {
    /// The address: of the cell, or of the array when `index` is there.
    at: Value<'r>,
    /// The term of the address, at `depth`.
    at_term: TermId,
    /// The type of that address.
    at_ty: Value<'r>,
    /// The type of the cell.
    cell: Value<'r>,
    /// The index of the cell in the array at `at`, its term at `depth`, and
    /// its type, `u64`.
    index: Option<(Value<'r>, TermId, Value<'r>)>,
    /// How many locals were in scope where the path was read.
    depth: Lvl,
    /// What is written.
    value: ExprId,
    /// The path, as a message writes it.
    text: String,
    origin: Origin,
}

impl<'r> Write<'r> {
    /// The entry `at`.
    fn at_entry(&self, ctx: &mut Ctx<'_, 'r>) -> Elab<'r, (&'static str, Entry<'r>)> {
        let term = self.here(ctx, self.at_term)?;
        Ok(("at", Entry::Term(term, self.at_ty)))
    }

    /// The entry `i`.
    fn index_entry(&self, ctx: &mut Ctx<'_, 'r>) -> Elab<'r, (&'static str, Entry<'r>)> {
        let (_, index, ty) = self
            .index
            .as_ref()
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let term = self.here(ctx, *index)?;
        Ok(("i", Entry::Term(term, *ty)))
    }

    /// A term of the path, shifted under the bindings made since it was
    /// read.
    fn here(&self, ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, TermId> {
        let by = ctx.depth().0.saturating_sub(self.depth.0);
        if by == 0 {
            return Ok(term);
        }
        Ok(lus_core::weaken::weaken(
            ctx.cx_mut(),
            term,
            self.depth,
            by,
        )?)
    }

    /// The entry `value`.
    fn value_entry(&self, ctx: &mut Ctx<'_, 'r>) -> Elab<'r, (&'static str, Entry<'r>)> {
        Ok(
            match value_written(ctx, &self.cell, self.value, self.origin)? {
                Some(term) => ("value", Entry::Term(term, self.cell)),
                None => ("value", Entry::Expr(self.value)),
            },
        )
    }

    /// `write`, bound around what `rest` makes.
    fn write(&self, ctx: &mut Ctx<'_, 'r>, rest: Rest<'_, 'r>) -> Elab<'r, TermId> {
        let write = ctx.cx().signature().builtins().global(Known::MemoryWrite);
        let entries = [self.at_entry(ctx)?, self.value_entry(ctx)?];
        let name = (self.origin, "write", self.text.as_str());
        bound_call(ctx, write, &entries, name, rest).map(|(term, _)| term)
    }

    /// The write of a constructor with fields left `.Uninitialized` into the
    /// empty cell (`lang.md` 2.10): `Begin` at the address, which stores the
    /// tag and gives an empty access to the cell of each field in the
    /// program and the shell, which keeps the constructor; then a write of
    /// each field given a value, in the order written, bound around what
    /// `rest` makes. A field that is itself such a constructor is started
    /// in its cell the same way. An erased or a `tracked` field has no cell:
    /// the mend finds it, so it is left out here.
    fn start(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        expected: &Value<'r>,
        rest: Rest<'_, 'r>,
    ) -> Elab<'r, TermId> {
        let Expr::Call { head, args } = ctx.expr(self.value) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Expr::Ctor(name) = ctx.expr(head) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some(ctor) = crate::names::constructor_of(ctx, &self.cell, name.sym)? else {
            return Err(crate::names::no_constructor(ctx, name, &self.cell));
        };
        let origin = self.origin;
        let loc = ctx.loc(origin);
        let access = ctx
            .cx()
            .signature()
            .builtins()
            .global(Known::MemoryAccess)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        // The whole access to the empty cell, which the write checked is
        // in scope.
        let mut found = None;
        for token in crate::tokens::unused(ctx)? {
            let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
                continue;
            };
            let Some(address) = args.get(1) else {
                continue;
            };
            if crate::call::converts_as_is(ctx, address, &self.at)? {
                found = Some(token);
                break;
            }
        }
        let Some(token) = found else {
            return Err(ElabError::of(Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!(
                    "a write of `{}` asks the access to its cell, and none is here",
                    self.text
                ),
            )));
        };
        let (path, _, access_ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        let at_term = self.here(ctx, self.at_term)?;
        let form = Form::Begin(at_term, path, ctor);
        let begun_ty = match form_judged(ctx, form)? {
            Ok(ty) => ty,
            Err(refused) => return Err(not_started(refused, &self.text, loc)),
        };
        // Which fields have a cell, by their number among the fields of the
        // constructor.
        let kept = Some(ctor)
            .filter(|_| lus_core::check::tokens::variant(ctx.cx(), &self.cell, 0).unwrap_or(false));
        let pieces = {
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            let empty = lus_core::check::tokens::cut_pieces(
                cx,
                levels,
                &mut locals,
                &access_ty,
                (None, kept),
                0,
            )?;
            match empty {
                Ok(pieces) => pieces,
                Err(refused) => return Err(not_started(refused, &self.text, loc)),
            }
        };
        let fields = ctx
            .cx()
            .signature()
            .ctor(ctor)
            .map(|decl| decl.own_fields)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let binders = ctx
            .cx()
            .store()
            .telescope(fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut given: Vec<(u32, Name, ExprId)> = Vec::new();
        for arg in ctx.args(args) {
            let Some(field) = arg.name else {
                return Err(ElabError::of(Diagnostic::new(
                    codes::NO_SUCH_FIELD,
                    ctx.expr_loc(arg.value),
                    "a constructor that leaves fields `.Uninitialized` names each field it writes"
                        .to_string(),
                )));
            };
            let text = ctx.text(field.sym).to_string();
            let Some(number) = binders
                .iter()
                .position(|binder| ctx.text_of(binder.name) == text)
            else {
                return Err(crate::names::no_constructor(ctx, name, &self.cell));
            };
            let number = u32::try_from(number).map_err(|_| CoreError::Malformed)?;
            if !pieces.iter().any(|one| one.field == number && one.cell) {
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::ERASED_DEFINITION_USED_AT_RUNTIME,
                        ctx.expr_loc(arg.value),
                        format!(
                            "`{text}` has no cell: a write that leaves fields `.Uninitialized` writes the fields with a cell, and the mend finds `{text}`; leave it out"
                        ),
                    )
                    .with_data("field", Data::str(text)),
                ));
            }
            if is_uninit_expr(ctx, arg.value) {
                continue;
            }
            let binder_name = binders
                .get(number as usize)
                .map(|binder| binder.name)
                .ok_or(ElabError::Core(CoreError::BadId))?;
            given.push((number, binder_name, arg.value));
        }
        crate::tokens::used_by(ctx, path, loc, crate::moves::BEGIN);
        let variant = kept.is_some();
        let form = ctx.cx_mut().store_mut().add_form(form);
        let value = ctx.add(Term::Form(form), origin);
        let tuple_name = ctx.made_name(&format!("{}.begin", self.text));
        let mut labels: Vec<String> = pieces
            .iter()
            .map(|one| format!("{}.{}", self.text, ctx.text_of(one.name)))
            .collect();
        labels.push(format!("the shell of {}", self.text));
        let start = Field {
            write: self,
            ctor,
            variant,
            given: &given,
        };
        with_tuple(
            ctx,
            (value, begun_ty),
            tuple_name,
            origin,
            expected,
            Some(&labels),
            &mut |ctx, _| start.fill(ctx, 0, expected, &mut *rest),
        )
    }

    /// `write_at`, bound around what `body` makes of the call and the local
    /// its result is bound to.
    fn write_at(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        body: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Applied<'r>, Lvl) -> Elab<'r, TermId>,
    ) -> Elab<'r, (TermId, Applied<'r>)> {
        let write_at = ctx.cx().signature().builtins().global(Known::MemoryWriteAt);
        let entries = [
            self.at_entry(ctx)?,
            self.index_entry(ctx)?,
            self.value_entry(ctx)?,
        ];
        let name = (self.origin, "write_at", self.text.as_str());
        bound_call_then(ctx, write_at, &entries, name, body)
    }

    /// A write at an index over a content of class `free`: `forget_at` then
    /// `write_at`, and the two updates at `i` they leave are one, by
    /// `second_update_overwrites_first` of the prelude, along which the access is cast
    /// (`lang.md` 2.10). `nat_i` is `natural(i)`.
    fn forget_at_then_write_at(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        builtins: &lus_term::signature::Builtins,
        nat_i: Value<'r>,
        rest: Rest<'_, 'r>,
    ) -> Elab<'r, TermId> {
        let origin = self.origin;
        let forget_at = builtins.global(Known::MemoryForgetAt);
        let (Some(nat), Some(init), Some(uninit), Some(update), Some(update_update)) = (
            builtins.type_con(Known::PreludeNatural),
            builtins.ctor(Known::PreludeContentInitialized),
            builtins.ctor(Known::PreludeContentUninitialized),
            builtins.global(Known::PreludeUpdate),
            builtins.global(Known::PreludeSecondUpdateOverwritesFirst),
        ) else {
            return Err(crate::operator::unknown_builtin(
                ctx.loc(origin),
                "second_update_overwrites_first",
                "prelude",
                "a write at an index over a content of class `free` leaves two updates of the cell, which are one by `second_update_overwrites_first` of the prelude",
            ));
        };
        let Some(array) = pointee(ctx, &self.at_ty)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let elem = self.cell;
        let nat_ty =
            lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
        let nat_term = ctx.quote(&nat_i)?;
        let entries = [self.at_entry(ctx)?, ("i", Entry::Term(nat_term, nat_ty))];
        let name = (origin, "forget_at", self.text.as_str());
        bound_call_then(ctx, forget_at, &entries, name, &mut |ctx, forgot, _| {
            let Some((cells, _)) = forgot.argument(ctx, "cells") else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let (array, elem, nat_i) = (array, elem, nat_i);
            self.write_at(ctx, &mut |ctx, wrote, level| {
                let Some((value, _)) = wrote.argument(ctx, "value") else {
                    return Err(ElabError::Core(CoreError::Malformed));
                };
                let written = lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![elem, value]));
                let forgotten = lus_core::make::ctor_value(ctx.cx(), uninit, ctx.cx().region().run(vec![elem]));
                let folded = applied(
                    ctx,
                    update,
                    vec![elem, cells, nat_i, written],
                )?;
                let folded = sized_update(ctx, &array, (&cells, &nat_i, &written), folded)?;
                let to = lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![array, folded]));
                let mut terms = Vec::with_capacity(5);
                for part in [&elem, &cells, &nat_i, &forgotten, &written] {
                    terms.push(ctx.quote(part)?);
                }
                let head = ctx.add_mention(lus_core::make::Head::Global(update_update), origin);
                let range = ctx.cx_mut().store_mut().add_terms(&terms);
                let lemma = ctx.add(Term::App(head, range), origin);
                let field = access_field(ctx, level)?;
                let (path, _, ty) = crate::tokens::at_path(ctx, level, &[(0, field)], origin)?;
                let along = Along::Cells(lemma);
                let cast = crate::moves::cast_token(ctx, origin, path, &ty, (2, &to), along)?;
                let Some((cast, ty)) = cast else {
                    return Err(crate::operator::unknown_builtin(
                        ctx.loc(origin),
                        "cast",
                        "prelude",
                        "the access a write at an index leaves is cast to one update of the cell by `cast` of the prelude",
                    ));
                };
                crate::tokens::used_by(ctx, path, ctx.loc(origin), "write_at");
                crate::moves::bound_token(ctx, &self.text, (cast, ty), origin, rest)
            })
            .map(|(term, _)| term)
        })
        .map(|(term, _)| term)
    }
}

/// `update(cells, i, value)`, the list `folded`, given for the array of
/// type `array` with the proof of its length (`lang.md` 2.10):
/// `update_keeps_length` of the prelude to `length(cells)`, then `array_length`,
/// since `cells` is the content of that array. The proof is written out,
/// so nothing is asked of 3.1 where the write stands.
fn sized_update<'r>(
    ctx: &mut Ctx<'_, 'r>,
    array: &Value<'r>,
    (cells, index, value): (&Value<'r>, &Value<'r>, &Value<'r>),
    folded: Value<'r>,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(trans), Some(length_update), Some(array_len), Some(length), Some(nat), Some(content)) = (
        builtins.global(Known::PreludeTransitivity),
        builtins.global(Known::PreludeUpdateKeepsLength),
        builtins.global(Known::PreludeArrayLength),
        builtins.global(Known::PreludeLength),
        builtins.type_con(Known::PreludeNatural),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(folded);
    };
    let Value::Array(parts) = ctx.force(array)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (elem, count) = (parts.0, parts.1);
    let cell = lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![elem]));
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let long = applied(ctx, length, vec![cell, folded])?;
    let short = applied(ctx, length, vec![cell, *cells])?;
    let first = applied(ctx, length_update, vec![elem, *cells, *index, *value])?;
    let second = applied(ctx, array_len, vec![elem, count, *cells])?;
    let proof = applied(ctx, trans, vec![nat, long, short, count, first, second])?;
    Ok(lus_core::eval::form_value(
        ctx.cx().region(),
        lus_core::value::FormValue::Sized(folded, proof),
    ))
}

/// A call of a declared function that the checker writes for a statement,
/// bound in front of what `body` makes, with its result in scope with no
/// name (`lang.md` 2.7 and 2.10). `text` is the place the statement names,
/// for messages. It gives the term and the call.
fn bound_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: Option<GlobalId>,
    entries: &[(&str, Entry<'r>)],
    (origin, name, text): (Origin, &str, &str),
    body: Rest<'_, 'r>,
) -> Elab<'r, (TermId, Applied<'r>)> {
    bound_call_then(
        ctx,
        global,
        entries,
        (origin, name, text),
        &mut |ctx, _, _| body(ctx),
    )
}

/// The same, where `body` reads the call and the local its result is bound
/// to.
fn bound_call_then<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: Option<GlobalId>,
    entries: &[(&str, Entry<'r>)],
    (origin, name, text): (Origin, &str, &str),
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Applied<'r>, Lvl) -> Elab<'r, TermId>,
) -> Elab<'r, (TermId, Applied<'r>)> {
    let global = global.ok_or(ElabError::Core(CoreError::BadId))?;
    let floor = ctx.request_floor();
    ctx.memory().asking = Some(text.to_string());
    let made = apply_named(ctx, global, entries, origin, name)
        .and_then(|made| crate::tokens::settle_statement(ctx, floor).map(|()| made));
    ctx.memory().asking = None;
    let made = made?;
    let here = ctx.locals_len();
    let bound = ctx.made_name(text);
    let ty = ctx.quote(&made.result)?;
    let level = ctx.push_bound(None, bound, made.result, None);
    let rest = body(ctx, &made, level);
    ctx.truncate_locals(here);
    let term = binding(ctx, bound, ty, Written::None, made.term, rest?, origin);
    Ok((term, made))
}

/// The name of the first field of the tuple a local holds: `access`, of
/// what a write gives.
fn access_field<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl) -> Elab<'r, Name> {
    let ty = crate::moves::local_type(ctx, level)?;
    let Value::TupleTy(fields, _) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(fields.telescope)
        .ok_or(CoreError::BadId)?;
    binders
        .first()
        .map(|binder| binder.name)
        .ok_or(ElabError::Core(CoreError::Malformed))
}

/// `natural(i)` of an index, a `u64`: what `natural` takes before the integer, then
/// the integer (`lang.md` 2.11).
fn index_nat<'r>(
    ctx: &mut Ctx<'_, 'r>,
    index: &Value<'r>,
    builtins: &lus_term::signature::Builtins,
) -> Elab<'r, Value<'r>> {
    let index_ty = index_type(ctx)?;
    let (Some(nat), Some(keys)) = (
        builtins.global(Known::FixedIntegersNatural),
        crate::holes::unsigned(ctx.cx(), &index_ty)?,
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut args: Vec<Value> = keys
        .into_iter()
        .map(|ctor| lus_core::make::ctor_value(ctx.cx(), ctor, ctx.cx().region().run(Vec::new())))
        .collect();
    args.push(*index);
    applied(ctx, nat, args)
}

/// The content of the cell at `index` of an array whose content is `content`:
/// `content_at(cells, index)`, forced, where the content is full. `None`
/// where it is not, or the prelude has no `content_at`.
fn held_at_index<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    content: &Value<'r>,
    index: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let Some(content_at) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeContentAt)
    else {
        return Ok(None);
    };
    let Some(cells) = held_value(ctx, content)? else {
        return Ok(None);
    };
    let held = applied(ctx, content_at, vec![*elem, cells, *index])?;
    Ok(Some(ctx.force(&held)?))
}

/// The value written to a cell whose type leaves other fields out
/// (`lang.md` 2.10): the cell takes a value of the field's type at any
/// value of those fields, which are found from the type of what is
/// written. It is the tuple of them and of the value. `None` for any other
/// cell, and for a value that is such a tuple already.
fn value_written<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    value: ExprId,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Value::TupleTy(closure, _) = ctx.force(cell)? else {
        return Ok(None);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if !lus_core::check::tokens::is_some_type(ctx.cx(), &binders) {
        return Ok(None);
    }
    let Some((last, left)) = binders.split_last() else {
        return Ok(None);
    };
    let checkpoint = ctx.checkpoint();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = closure.env;
        let mut terms = Vec::with_capacity(binders.len());
        for binder in left {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let was = ctx.set_erased(ErasedAs::Argument);
            let fresh = ctx.fresh_meta(&ty, origin);
            ctx.set_position(was);
            let (term, found) = fresh?;
            env = env.push(ctx.cx().region(), found);
            terms.push(term);
        }
        let ty = ctx.eval_in(&env, last.ty)?;
        terms.push(check(ctx, value, &ty)?);
        let whole = ctx.quote(cell)?;
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        Ok(ctx.add(Term::Tuple(whole, range), origin))
    })(ctx);
    match made {
        Ok(term) => Ok(Some(term)),
        // The value is checked against the type of the cell as it stands.
        Err(ElabError::Mismatch(_)) => {
            ctx.rewind(checkpoint);
            Ok(None)
        }
        Err(other) => Err(other),
    }
}

/// Whether `mutable x = e;` writes the cell of a local with an address, and so
/// is no rebinding (`lang.md` 2.10).
pub fn writes_a_cell<'r>(ctx: &Ctx<'_, 'r>, target: ExprId) -> bool {
    cell_of_name(ctx, target).is_some()
}

// ---- what the hoist points bind ------------------------------------------------------

/// Whether a hoist point binds this expression in front of its statement as
/// a form of memory: a read through an address, an address that a call or a
/// read makes, a string literal with its `Frozen`, or the cell of an
/// `alloca` (`lang.md` 2.10, 2.11, 4.2).
pub fn binds<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    if !addresses_are_values(ctx) {
        return false;
    }
    match ctx.expr(expr) {
        // With no `Text` in the run the literal has no type, and the
        // literal itself says so (LUS1004) when it is elaborated.
        Expr::Str(_) => {
            let builtins = ctx.cx().signature().builtins();
            builtins.global(Known::MemoryFrozen).is_some()
                && builtins.global(Known::EffectsText).is_some()
        }
        Expr::AddressOf(inner) => {
            (!matches!(ctx.expr(inner), Expr::Name(_)) && is_memory(ctx, inner))
                || ref_constant_of(ctx, inner).is_some()
                || in_constant(ctx, inner).is_some()
                || is_local_constant(ctx, inner)
                || in_local_constant(ctx, inner).is_some()
        }
        Expr::Name(_) | Expr::Path { .. } => {
            is_memory(ctx, expr) || names_constant_address(ctx, expr).is_some()
        }
        Expr::Deref(_) | Expr::Index { .. } => is_memory(ctx, expr),
        Expr::Call { .. } => is_alloca(ctx, expr),
        _ => false,
    }
}

/// Whether `expr` is a call of `alloca` in code that runs: it makes the
/// cell of a local (`lang.md` 4.2).
fn is_alloca<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    let Expr::Call { head, .. } = ctx.expr(expr) else {
        return false;
    };
    let alloca = ctx.cx().signature().builtins().global(Known::MemoryAlloca);
    ctx.position() == Position::Runtime
        && !ctx.at_top_level()
        && alloca.is_some()
        && crate::names::global_named(ctx, head) == alloca
}

/// `alloca(T, count)` in code that runs (`lang.md` 4.2): the cell of a
/// local of `Array(T, natural(count))`. The cell is bound in front of the
/// statement and its scope is the rest of the innermost block, at whose `}`
/// it ends as the cell of any local does. What the call gives is the
/// address and the access of the cell; the frame mark stays in the cell for
/// its end.
fn bind_alloca<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let bad = || ElabError::Core(CoreError::BadId);
    let origin = ctx.origin_of_expr(expr);
    let block = crate::block::innermost_block(ctx).ok_or_else(bad)?;
    // The call is read as any call is, for the type of the cell; it stands
    // in code, where its cell is bound.
    ctx.stand_in_code(expr);
    let (call, result) = infer(ctx, expr)?;
    let name = crate::tokens::name_of_call(ctx, expr, call);
    let here = ctx.locals_len();
    let known = ctx.memory_now().cells.len();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        // `Array(T, natural(count))`, read off the address the call gives.
        let Value::TupleTy(fields, _) = ctx.force(&result)? else {
            return Err(bad());
        };
        let declared = ctx
            .cx()
            .store()
            .telescope(fields.telescope)
            .ok_or_else(bad)?
            .to_vec();
        let first = declared.first().ok_or_else(bad)?;
        let at_ty = ctx.eval_in(&fields.env, first.ty)?;
        let array = pointee(ctx, &at_ty)?.ok_or_else(bad)?;
        let array_term = ctx.quote(&array)?;
        let form = Form::Cell(array_term);
        let cell_ty = form_type(ctx, form)?;
        let form = ctx.cx_mut().store_mut().add_form(form);
        let cell_term = ctx.add(Term::Form(form), origin);
        let cell_ty_term = ctx.quote(&cell_ty)?;
        let cell = ctx.push_bound(None, name, cell_ty, None);
        let leaves = scope_leaves(ctx, block);
        let site = ctx.loc(origin);
        ctx.memory().cells.push(CellLocal {
            name,
            value: cell,
            cell,
            ty: array,
            leaves,
            site,
            in_frame: false,
        });
        // The access moves out of the cell into what the call gives.
        let at = cell_field(ctx, cell, CELL_AT, origin)?;
        let access = cell_field(ctx, cell, CELL_ACCESS, origin)?;
        crate::tokens::used(ctx, access, ctx.loc(origin));
        let whole = ctx.quote(&cell_ty)?;
        let Some(Term::TupleTy(telescope, class)) = ctx.cx().store().term(whole) else {
            return Err(bad());
        };
        let binders = ctx
            .cx()
            .store()
            .telescope(telescope)
            .ok_or_else(bad)?
            .to_vec();
        // The fields of the cell but its frame mark, under the names the
        // call declares.
        let mut given = binders.get(..CELL_FRAME as usize).ok_or_else(bad)?.to_vec();
        for (field, named) in given.iter_mut().zip(&declared) {
            field.name = named.name;
        }
        let given = ctx.cx_mut().store_mut().add_telescope(&given);
        let given_term = ctx.add(Term::TupleTy(given, class), origin);
        let given_ty = ctx.eval(given_term)?;
        let fields = ctx.cx_mut().store_mut().add_terms(&[at, access]);
        let tuple = ctx.add(Term::Tuple(given_term, fields), origin);
        // Defined, so that the address it gives is the address of the cell,
        // which the access names.
        let tuple_value = ctx.eval(tuple)?;
        let gave = ctx.push_defined(None, name, given_ty, tuple_value);
        ctx.set_in_front(expr, Some(InFront::Part(gave, given_ty)));
        let body = crate::moves::retried(ctx, expected, rest)?;
        let body = binding(ctx, name, given_term, Written::None, tuple, body, origin);
        Ok(binding(
            ctx,
            name,
            cell_ty_term,
            Written::None,
            cell_term,
            body,
            origin,
        ))
    })(ctx);
    ctx.memory().cells.truncate(known);
    ctx.truncate_locals(here);
    made
}

/// The constant whose value a top-level name is an address inside of, when
/// the name is one: `entry = table[3].pointer;` at the top level. A mention of
/// the name is its value form, so the address is made where it is
/// mentioned, with the `Frozen` of the constant (`lang.md` 2.15).
fn names_constant_address<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<GlobalId> {
    let (term, ty) = top_global(ctx, expr)?;
    if !matches!(pointee(ctx, &ty), Ok(Some(_))) {
        return None;
    }
    let Some(Term::Global(global, ..)) = ctx.cx().store().term(term) else {
        return None;
    };
    if !ctx.cx().signature().global(global)?.has_body() {
        return None;
    }
    let value = ctx.eval(term).ok()?;
    match placed(ctx, &value) {
        Ok(Some(Placed::Constant(constant))) => Some(constant),
        _ => None,
    }
}

/// Binds a form of memory in front of what `rest` makes, and says which
/// local holds its value (`lang.md` 2.10). `expected` is the type of what
/// follows.
pub fn bind<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    match ctx.expr(expr) {
        Expr::Call { .. } => bind_alloca(ctx, expr, expected, rest),
        Expr::Str(_) => frozen_literal(ctx, expr, expected, rest),
        Expr::Name(_) | Expr::Path { .. }
            if !is_memory(ctx, expr)
                && let Some(global) = names_constant_address(ctx, expr) =>
        {
            frozen_fact(ctx, expr, Form::ConstantFrozen(global), expected, rest)
        }
        Expr::AddressOf(inner) if let Some(global) = ref_constant_of(ctx, inner) => {
            frozen_fact(ctx, expr, Form::ConstantFrozen(global), expected, rest)
        }
        Expr::AddressOf(inner) if is_local_constant(ctx, inner) => {
            let value = local_constant_value(ctx, inner)?;
            frozen_fact(
                ctx,
                expr,
                Form::ValueFrozen(value.0, value.1),
                expected,
                rest,
            )
        }
        Expr::AddressOf(inner) if let Some(root) = in_local_constant(ctx, inner) => {
            let value = local_constant_value(ctx, root)?;
            frozen_fact(
                ctx,
                expr,
                Form::ValueFrozen(value.0, value.1),
                expected,
                &mut |ctx| bind_address(ctx, expr, inner, expected, &mut *rest),
            )
        }
        // A place inside a constant: the `Frozen` of the constant holds
        // where the address is made, and a read goes through it.
        Expr::AddressOf(inner) if let Some(global) = in_constant(ctx, inner) => frozen_fact(
            ctx,
            expr,
            Form::ConstantFrozen(global),
            expected,
            &mut |ctx| bind_address(ctx, expr, inner, expected, &mut *rest),
        ),
        Expr::AddressOf(inner) => bind_address(ctx, expr, inner, expected, rest),
        // A cell inside a constant is read through the `Frozen` of the
        // constant, which holds where the read is (`lang.md` 2.15).
        _ if let Some(form) = constant_frozen(ctx, expr)? => {
            frozen_fact(ctx, expr, form, expected, &mut |ctx| {
                read_place(ctx, expr, expected, &mut *rest)
            })
        }
        _ => read_place(ctx, expr, expected, rest),
    }
}

/// The `Frozen` of the constant a path of field and index steps starts at:
/// a top-level one, a key or a local constant (`lang.md` 2.15).
fn constant_frozen<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Option<Form>> {
    if let Some(global) = in_constant(ctx, expr) {
        return Ok(Some(Form::ConstantFrozen(global)));
    }
    match in_local_constant(ctx, expr) {
        Some(root) => {
            let (ty, value) = local_constant_value(ctx, root)?;
            Ok(Some(Form::ValueFrozen(ty, value)))
        }
        None => Ok(None),
    }
}

/// Whether a path of field and index steps starts at a constant.
fn in_any_constant<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    in_constant(ctx, expr).is_some() || in_local_constant(ctx, expr).is_some()
}

/// Reads the cell a path names, and binds what it gives in front of what
/// `rest` makes.
fn read_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    with_place(ctx, expr, Some(expected), &mut |ctx, place| {
        let text = place.text.clone();
        with_read(
            ctx,
            place,
            origin,
            Some(expected),
            &mut |ctx, (level, ty)| {
                // A local read by its name is the value its cell holds:
                // where the type of the cell leaves parameters out, the
                // value of that some-type (`lang.md` 2.10).
                let unpacked = match cell_of_name(ctx, expr) {
                    Some(_) => crate::some::inner(ctx, &ty, &Value::var(level))?,
                    None => None,
                };
                let Some(inner) = unpacked else {
                    ctx.set_in_front(expr, Some(InFront::Part(level, ty)));
                    return rest(ctx);
                };
                let got = var(ctx, level, origin)?;
                let value = ctx.add(Term::Proj(got, inner.number, inner.name), origin);
                let ty_term = ctx.quote(&inner.ty)?;
                let here = ctx.locals_len();
                let name = ctx.made_name(&text);
                let held = ctx.eval(value)?;
                let bound = ctx.push_defined(None, name, inner.ty, held);
                ctx.set_in_front(expr, Some(InFront::Part(bound, inner.ty)));
                let body = rest(ctx);
                ctx.truncate_locals(here);
                Ok(binding(
                    ctx,
                    name,
                    ty_term,
                    Written::None,
                    value,
                    body?,
                    origin,
                ))
            },
        )
    })
}

/// A string literal has `Frozen(literal, bytes)` (`lang.md` 2.11): the fact
/// is bound in front of the statement the literal stands in, where the
/// search reads it.
fn frozen_literal<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(id) = crate::operator::literal(ctx, expr) else {
        return rest(ctx);
    };
    frozen_fact(ctx, expr, Form::Frozen(id), expected, rest)
}

/// Binds a `Frozen` that holds with nothing written, of a string literal
/// or of the address of a constant, in front of the statement `expr` stands
/// in (`lang.md` 4.6).
fn frozen_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    form: Form,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let ty = form_type(ctx, form)?;
    let form = ctx.cx_mut().store_mut().add_form(form);
    let term = ctx.add(Term::Form(form), origin);
    let value = ctx.eval(term)?;
    let ty_term = ctx.quote(&ty)?;
    let here = ctx.locals_len();
    let name = ctx.no_name();
    let was = ctx.set_erased(ErasedAs::Binding);
    ctx.push_defined(None, name, ty, value);
    ctx.set_position(was);
    ctx.set_anonymous(Anonymous::Statement(ctx.expr_loc(expr)));
    // A request of what follows may be answered by the fact: the read
    // through it is written under it (`lang.md` 4.6).
    let body = crate::moves::retried(ctx, expected, rest);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty_term,
        Written::Ghost,
        term,
        body?,
        origin,
    ))
}

/// Binds the address of the place `inner` in front of what `rest` makes.
fn bind_address<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    inner: ExprId,
    expected: &Value<'r>,
    rest: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    with_place(ctx, inner, Some(expected), &mut |ctx, place| {
        field_has_a_cell(ctx, expr, &place)?;
        materialized(ctx, place, origin, Some(expected), &mut |ctx, place| {
            let here = ctx.locals_len();
            let name = ctx.made_name(&format!("{}.pointer", place.text));
            let value = ctx.eval(place.at)?;
            let ty = ctx.quote(&place.at_ty)?;
            let level = ctx.push_defined(None, name, place.at_ty, value);
            ctx.set_in_front(expr, Some(InFront::Part(level, place.at_ty)));
            let body = rest(ctx);
            ctx.truncate_locals(here);
            Ok(binding(
                ctx,
                name,
                ty,
                Written::None,
                place.at,
                body?,
                origin,
            ))
        })
    })
}

/// LUS2038 where `place` is a field that occupies no cell: an erased field
/// and a token have no address, since a path to one is a projection of the
/// content (`lang.md` 2.10). The core's rule for the address of a field
/// says which fields those are.
fn field_has_a_cell<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, place: &Place<'r>) -> Elab<'r, ()> {
    let form = match ctx.cx().store().term(place.at) {
        Some(Term::Form(form)) => ctx.cx().store().form(form),
        _ => None,
    };
    let Some(form @ Form::Field(..)) = form else {
        return Ok(());
    };
    match form_judged(ctx, form)? {
        Err(why) if why.code() == lus_core::check::CheckCode::NoPlace => Err(ElabError::of(
            Diagnostic::new(
                codes::REF_OF_NO_PLACE,
                ctx.expr_loc(expr),
                format!("`{}`: {}", place.text, why.text()),
            )
            .with_data("what", Data::str(place.text.clone())),
        )),
        _ => Ok(()),
    }
}

// ---- where nothing is bound ------------------------------------------------------------

/// Whether an expression is a path: a name followed by steps (`lang.md`
/// 2.10). Only a path can name a place.
pub(crate) fn is_path<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    matches!(
        ctx.expr(expr),
        Expr::Name(_) | Expr::Path { .. } | Expr::Index { .. } | Expr::Deref(_)
    )
}

/// LUS2038: `.pointer` or an index step on what is no place (`lang.md` 2.10).
/// `lacks` says what the value has not, for want of a cell.
pub(crate) fn no_place<'r>(loc: Loc, lacks: &str) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::REF_OF_NO_PLACE,
            loc,
            format!("this is no place, so {lacks}: keep the value in a variable first"),
        )
        .with_data("what", Data::str("a value")),
    )
}

/// `place.pointer` (`lang.md` 2.10): the address of a place. `.pointer` of what is
/// no place is LUS2038.
pub fn address<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    inner: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    let loc = ctx.expr_loc(expr);
    // `.pointer` gives a `Pointer` of `memory.lus`, which a run has to have
    // (`lang.md` 2.10 and section 8, LUS1004).
    if !addresses_are_values(ctx) {
        return Err(crate::operator::unknown_builtin(
            loc,
            "Pointer",
            "memory",
            "the step `.pointer` gives a `Pointer` of the module `memory`",
        ));
    }
    if !is_path(ctx, inner) {
        return Err(no_place(loc, "it has no address"));
    }
    // A key and a local constant are constants: `.pointer` of one is the
    // address of its value in read-only static data (`lang.md` 2.15).
    if is_local_constant(ctx, inner) {
        let (ty, value) = local_constant_value(ctx, inner)?;
        let form = Form::ValueRef(ty, value);
        let ty = form_type(ctx, form)?;
        let form = ctx.cx_mut().store_mut().add_form(form);
        let origin = ctx.origin_of_expr(expr);
        return Ok((ctx.add(Term::Form(form), origin), ty));
    }
    if !is_memory(ctx, inner) {
        let text = crate::path::text_of(ctx, inner);
        // A local of the program whose `.pointer` is taken is a cell from its
        // binding, whatever binds it (`lang.md` 2.10). One that is none is
        // held at `ghost`.
        let in_program = match root_of(ctx, inner) {
            Some((sym, _)) => ctx
                .lookup_local(sym)
                .and_then(|at| ctx.local(at))
                .is_some_and(|local| local.in_program),
            None => false,
        };
        if in_program {
            return Err(ElabError::Core(CoreError::Malformed));
        }
        // A top-level definition that is a value in the program is a
        // constant, and `.pointer` of it is the address of its value in static
        // data (`lang.md` 2.15): it is a place.
        if let Some(global) = ref_constant_of(ctx, inner) {
            let form = Form::ConstantRef(global);
            let ty = form_type(ctx, form)?;
            let form = ctx.cx_mut().store_mut().add_form(form);
            let origin = ctx.origin_of_expr(expr);
            return Ok((ctx.add(Term::Form(form), origin), ty));
        }
        // A field or an element of a constant is a place inside its value
        // in static data (`lang.md` 2.15).
        if in_constant(ctx, inner).is_some() || in_local_constant(ctx, inner).is_some() {
            return address_of_place(ctx, expr, inner);
        }
        return Err(ElabError::of(
            Diagnostic::new(
                codes::REF_OF_NO_PLACE,
                loc,
                format!("`{text}` is no place, so it has no address: a place is a variable held at `linear` or `free`, a field or an element of a place, or the `.dereference` of an address"),
            )
            .with_data("what", Data::str(text)),
        ));
    }
    address_of_place(ctx, expr, inner)
}

/// The address of the place `inner` names, where nothing is bound.
fn address_of_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    inner: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    let origin = ctx.origin_of_expr(expr);
    let mut found = None;
    let term = with_place(ctx, inner, None, &mut |ctx, place| {
        // An element at a closed index inside static memory has an address
        // that nothing binds (`lang.md` 2.15).
        let place = match place.index {
            Some(number) => match static_element(ctx, &place, number)? {
                Some(place) => place,
                None => erased_element(ctx, &place, number, origin)?,
            },
            None => place,
        };
        field_has_a_cell(ctx, expr, &place)?;
        found = Some(place.at_ty);
        Ok(place.at)
    })?;
    let ty = found.ok_or(ElabError::Core(CoreError::Malformed))?;
    Ok((term, ty))
}

/// A top-level name whose value is an address the linker resolves: a
/// declared value of type `Pointer(T)`, or the name of a cell of static memory
/// (`lang.md` 2.2). A path goes through it as through any address.
fn top_address<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<(Value<'r>, Value<'r>)> {
    let global = top_global(ctx, expr)?;
    let (term, ty) = global;
    let Some(Term::Global(id, ..)) = ctx.cx().store().term(term) else {
        return None;
    };
    let declared = ctx.cx().signature().global(id).is_some_and(|decl| {
        decl.lacks_body() && decl.kind == lus_term::signature::GlobalKind::Extern
    });
    if !declared || !matches!(pointee(ctx, &ty), Ok(Some(_))) {
        return None;
    }
    let value = ctx.eval(term).ok()?;
    Some((value, ty))
}

/// The top-level name `expr` writes, bare or through a module, with its
/// type: a term that is a global. `None` for a local and for anything else.
fn top_global<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<(TermId, Value<'r>)> {
    let global = crate::names::global_named(ctx, expr)?;
    let origin = ctx.origin_of_expr(expr);
    crate::generalize::mention(ctx, global, origin).ok()
}

/// The constant a path of field and index steps starts at, when it has a
/// step: it names a place inside the value of the constant in static data.
fn in_constant<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<GlobalId> {
    let mut at = expr;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Path { base, .. } | Expr::Index { base, .. } => {
                if let Some(global) = constant_of(ctx, base) {
                    return Some(global);
                }
                at = base;
            }
            _ => return None,
        }
    }
    None
}

/// The key or the local constant a path of field and index steps starts
/// at, when it has a step: it names a place inside that value in static
/// data (`lang.md` 2.15).
fn in_local_constant<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<ExprId> {
    let mut at = expr;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Path { base, .. } | Expr::Index { base, .. } => {
                if is_local_constant(ctx, base) {
                    return Some(base);
                }
                at = base;
            }
            _ => return None,
        }
    }
    None
}

/// The place of the value of the constant `expr` names: the cell at its
/// address in static data.
fn constant_place<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    text: String,
) -> Elab<'r, Option<Place<'r>>> {
    let form = match constant_of(ctx, expr) {
        Some(global) => Form::ConstantRef(global),
        None if is_local_constant(ctx, expr) => {
            let (ty, value) = local_constant_value(ctx, expr)?;
            Form::ValueRef(ty, value)
        }
        None => return Ok(None),
    };
    let at_ty = form_type(ctx, form)?;
    let Some(cell) = pointee(ctx, &at_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let form = ctx.cx_mut().store_mut().add_form(form);
    let origin = ctx.origin_of_expr(expr);
    let at = ctx.add(Term::Form(form), origin);
    Ok(Some(Place {
        at,
        at_ty,
        cell,
        index: None,
        text,
        of_field: false,
    }))
}

/// The top-level definition `expr` names, when it is a value in the
/// program: one with a body, of a type of class `linear` or `free` that is no
/// function type (`lang.md` 2.15). It is a constant, and `.pointer` of it is
/// the address of its value in static data.
fn constant_of<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<GlobalId> {
    constant_named(ctx, expr, false)
}

/// The constant whose address `.pointer` of `expr` is: [`constant_of`], or the
/// name of a cell of static memory or of a declared value. Such a name has
/// no body, and its value is the address it names, so `.pointer` of it is the
/// address of a word of static data that holds that address (`lang.md`
/// 2.15). A step on such a name goes through the address it names, so only
/// `.pointer` reads it as a constant.
fn ref_constant_of<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<GlobalId> {
    constant_named(ctx, expr, true)
}

/// Whether `expr` names a key or a local of type `constant T` (`lang.md`
/// 2.15) whose value is of class `linear` or `free` and no function: a constant,
/// whose `.pointer` is the address of its value in static data.
fn is_local_constant<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    let Expr::Name(name) = ctx.expr(expr) else {
        return false;
    };
    let Some(local) = ctx.lookup_local(name.sym).and_then(|at| ctx.local(at)) else {
        return false;
    };
    if !local.key && local.constant.is_none() {
        return false;
    }
    let ty = local.ty;
    if matches!(ctx.force(&ty), Ok(Value::Pi(..)) | Err(_)) {
        return false;
    }
    matches!(
        crate::roles::class_here(ctx, &ty),
        Ok(Class4::One | Class4::Many)
    )
}

/// The type and the value of the key or the local constant `expr` names:
/// the key itself, which each copy gives, or the value form the constant
/// holds there as it is written, which is no local of the program
/// (`lang.md` 2.15). The form of its address carries the type, which the
/// value form of an array, a list, does not have.
fn local_constant_value<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, (TermId, TermId)> {
    if let Expr::Name(name) = ctx.expr(expr)
        && let Some(local) = ctx.lookup_local(name.sym).and_then(|at| ctx.local(at))
        && let Some(written) = local.constant.map(|constant| *constant.get())
    {
        let ty = local.ty;
        let depth = ctx.depth();
        let value = lus_core::quote::quote_constant(
            ctx.cx_mut(),
            depth,
            &ty,
            &written,
            lus_core::quote::QuoteMode::Folded,
            0,
        )?;
        return Ok((ctx.quote(&ty)?, value));
    }
    let (value, ty) = crate::expr::infer(ctx, expr)?;
    Ok((ctx.quote(&ty)?, value))
}

/// The one reading behind both: `named` admits a declared name with no body.
fn constant_named<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, named: bool) -> Option<GlobalId> {
    let (term, ty) = top_global(ctx, expr)?;
    let Some(Term::Global(global, ..)) = ctx.cx().store().term(term) else {
        return None;
    };
    // A forward declaration has no body either, and is no value yet.
    let defined = ctx.cx().signature().global(global).is_some_and(|decl| {
        decl.has_body() || (named && decl.kind == lus_term::signature::GlobalKind::Extern)
    });
    if !defined || matches!(ctx.force(&ty), Ok(Value::Pi(..)) | Err(_)) {
        return None;
    }
    let class = crate::roles::class_here(ctx, &ty).ok()?;
    matches!(class, Class4::One | Class4::Many).then_some(global)
}

/// A path that names a cell in memory, where no hoist point bound its read.
/// In an erased position a local with an address is the content of its
/// cell, and a path goes through no `Pointer` (`lang.md` 2.10). `None` for a
/// path that names no cell, and for one that the rules of a value read.
pub fn read<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if !is_memory(ctx, expr) {
        return Ok(None);
    }
    let origin = ctx.origin_of_expr(expr);
    let text = crate::path::text_of(ctx, expr);
    if ctx.position() != Position::Erased {
        return Err(unbound_read());
    }
    if let Some(cell) = cell_of_name(ctx, expr) {
        return erased_content(ctx, &cell, origin).map(Some);
    }
    // A projection of the content of a local with an address is read as a
    // path on a value is.
    if root_is_a_cell(ctx, expr) {
        return Ok(None);
    }
    Err(through_an_address(ctx.expr_loc(expr), text))
}

/// LUS2011: a path in an erased position that goes through an address,
/// which says nothing of what its cell holds (`lang.md` 2.10).
pub(crate) fn through_an_address<'r>(loc: Loc, text: String) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("`{text}` goes through an address, which says nothing of what its cell holds: in an erased position the content is named through the access"),
        )
        .with_data("name", Data::str(text)),
    )
}

/// A read through an address in code that no hoist point bound. Every
/// expression that runs stands under a statement, which binds its reads in
/// front of it (`lang.md` 2.7 and 2.12), so this is the compiler's own fault.
fn unbound_read<'r>() -> ElabError<'r> {
    ElabError::Core(CoreError::Malformed)
}

/// Whether a path is fields of a local with an address and nothing else.
fn root_is_a_cell<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    let mut at = expr;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(_) => return cell_of_name(ctx, at).is_some(),
            Expr::Path { base, .. } => at = base,
            _ => return false,
        }
    }
    false
}

/// The local at this level read by its name, when it has an address and no
/// hoist point bound the read: its content in an erased position.
pub fn name_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    level: Lvl,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Some(cell) = cell_at(ctx, level) else {
        return Ok(None);
    };
    if ctx.position() != Position::Erased {
        return Err(unbound_read());
    }
    erased_content(ctx, &cell, origin).map(Some)
}

/// The content of the cell of a local, where it is only mentioned: what the
/// access in scope says it holds (`lang.md` 2.10).
fn erased_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &CellLocal<'r>,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let access = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryAccess)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let at = cell_field(ctx, cell.cell, CELL_AT, origin)?;
    let at = ctx.eval(at)?;
    let text = ctx.text_of(cell.name);
    let loc = ctx.loc(origin);
    let held = match crate::tokens::token_at(ctx, Former::Global(access), &at, origin)? {
        Some(held) => arguments_of(ctx, &held, access, 4)?,
        None => None,
    };
    let Some(content) = held.and_then(|args| args.get(2).cloned()) else {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!("there is no access to `{text}` here, so nothing says what it holds"),
            )
            .with_data("binder", Data::str(text)),
        ));
    };
    match held_value(ctx, &content)? {
        // The local is the value its cell holds: where the type of the cell
        // leaves parameters out, the value of that some-type.
        Some(value) => match crate::some::inner(ctx, &cell.ty, &value)? {
            Some(inner) => {
                let value = lus_core::eval::project(ctx.cx(), value, inner.number, inner.name)?;
                Ok((ctx.quote(&value)?, inner.ty))
            }
            None => Ok((ctx.quote(&value)?, cell.ty)),
        },
        None => Err(ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                loc,
                format!("`{text}` is not known to be full"),
            )
            .with_data("path", Data::str(text)),
        )),
    }
}

// ---- the search meets addresses --------------------------------------------------------

/// Whether two arguments of a request and of a candidate are the same,
/// beyond conversion.
pub enum Same<'r> {
    /// The goal `Equal` of the two is proved: the token is cast along the
    /// proof.
    Proved(TermId),
    /// They are proved apart.
    Apart,
    /// The address asked is a field, a cell or the bytes of a step below
    /// the other: what is held there is a token above the one asked
    /// (`lang.md` 4.6), whatever the hypotheses say of the two numbers.
    Below,
    /// Neither is proved: what the checker has to say of it.
    NotKnown(Box<Doubt<'r>>),
    /// One of them still mentions an unknown.
    Waits,
}

/// Two addresses that are neither proved the same nor proved apart.
#[derive(Clone)]
pub struct Doubt<'r> {
    /// The address of the candidate.
    pub held: String,
    /// The address that is asked.
    pub asked: String,
    /// The counterexample, as the arithmetic of `lang.md` 3.1 writes it.
    pub counterexample: Option<String>,
    /// The question that was not decided: the equation of the two
    /// addresses, and the address of the candidate.
    pub question: (Value<'r>, Value<'r>),
    /// The error of the limit that kept the question from being decided,
    /// where one did: it says nothing of the two addresses (`lang.md`
    /// section 8).
    pub limit: Option<Box<Diagnostic>>,
}

/// Whether two addresses are apart by where their paths from one root part
/// (`lang.md` 4.6): at two fields of one record, which are two cells, or at
/// two runs of one array that cover no cell in common. Whatever lies inside
/// the two is apart too.
fn apart_by_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    origin: Origin,
) -> Elab<'r, bool> {
    use crate::address::Part;
    let (one, first) = crate::address::path(ctx, asked)?;
    let (other, second) = crate::address::path(ctx, held)?;
    if !crate::call::converts_as_is(ctx, &one, &other)? {
        return Ok(false);
    }
    let (first, second) = (crate::address::parts(first), crate::address::parts(second));
    for (part, other_part) in first.iter().zip(&second) {
        match (part, other_part) {
            // Two fields of two constructors may lie at one offset: nothing
            // says they are apart (`lang.md` 2.10).
            (Part::Field(_, one), Part::Field(_, other)) if one != other => return Ok(false),
            (Part::Field(one, _), Part::Field(other, _)) if one != other => return Ok(true),
            (Part::Field(..), Part::Field(..)) | (Part::Bytes, Part::Bytes) => {}
            (Part::Run(one), Part::Run(other)) => {
                if let Some(apart) = runs_apart(ctx, one, other, origin)? {
                    return Ok(apart);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// Whether two addresses are inside two fields of one record, read along
/// their paths from one root before any run of an array: two cells, so
/// apart, with no question of 3.1 ([`apart_by_path`]).
pub(crate) fn apart_by_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Elab<'r, bool> {
    use crate::address::Part;
    let (first_root, first) = crate::address::path(ctx, one)?;
    let (second_root, second) = crate::address::path(ctx, other)?;
    if !crate::call::converts_as_is(ctx, &first_root, &second_root)? {
        return Ok(false);
    }
    let (first, second) = (crate::address::parts(first), crate::address::parts(second));
    for (part, other_part) in first.iter().zip(&second) {
        match (part, other_part) {
            // Two constructors of one variant may lie at one offset.
            (Part::Field(_, one), Part::Field(_, other)) if one != other => return Ok(false),
            (Part::Field(one, _), Part::Field(other, _)) if one != other => return Ok(true),
            (Part::Field(..), Part::Field(..)) | (Part::Bytes, Part::Bytes) => {}
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// Whether two runs of one array are apart: `Some(true)` where they cover
/// no cell in common, `None` where they are one run and the paths go on
/// inside it, `Some(false)` where nothing is known. Each run is brought to
/// the cells of the array it covers by the laws of addresses
/// (`lang.md` 3.2): computed where its numbers are written out, and
/// otherwise asked of 3.1 as `NaturalLessOrEqual(natural_sum(i, m), j)`, the first ending at or
/// before the start of the second, or the other way.
fn runs_apart<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &[crate::address::Step<'r>],
    other: &[crate::address::Step<'r>],
    origin: Origin,
) -> Elab<'r, Option<bool>> {
    if let (Some(first), Some(second)) = (
        crate::address::cells_of(ctx, one)?,
        crate::address::cells_of(ctx, other)?,
    ) {
        let ((start, count, _), (other_start, other_count, _)) = (&first, &second);
        if start + count <= *other_start || other_start + other_count <= *start {
            return Ok(Some(true));
        }
        return Ok(match first == second {
            true => None,
            false => Some(false),
        });
    }
    if same_run(ctx, one, other)? {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(add), Some(le)) = (
        builtins.global(Known::PreludeNaturalSum),
        builtins.global(Known::PreludeNaturalLessOrEqual),
    ) else {
        return Ok(Some(false));
    };
    let (Some((start, count)), Some((other_start, other_count))) =
        (covered(ctx, one, add)?, covered(ctx, other, add)?)
    else {
        return Ok(Some(false));
    };
    for ((start, count), next) in [
        ((&start, &count), &other_start),
        ((&other_start, &other_count), &start),
    ] {
        let end = applied(ctx, add, vec![*start, *count])?;
        let before = applied(ctx, le, vec![end, *next])?;
        if let Asked::Proved(_) = ctx.ask_quietly(&before, origin)? {
            return Ok(Some(true));
        }
    }
    Ok(Some(false))
}

/// Whether two runs are written step for step the same.
fn same_run<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &[crate::address::Step<'r>],
    other: &[crate::address::Step<'r>],
) -> Elab<'r, bool> {
    use crate::address::Step;
    if one.len() != other.len() {
        return Ok(false);
    }
    for (step, other_step) in one.iter().zip(other) {
        let same = match (step, other_step) {
            (Step::Cell { index: one, .. }, Step::Cell { index: other, .. }) => {
                crate::call::converts_as_is(ctx, one, other)?
            }
            (
                Step::Range {
                    from: one,
                    count: cells,
                    ..
                },
                Step::Range {
                    from: other,
                    count: other_cells,
                    ..
                },
            ) => {
                crate::call::converts_as_is(ctx, one, other)?
                    && crate::call::converts_as_is(ctx, cells, other_cells)?
            }
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The first cell of its array that a run covers and how many, as values:
/// the starts of its steps added up, and the count of its last range, or
/// one for a cell.
fn covered<'r>(
    ctx: &mut Ctx<'_, 'r>,
    run: &[crate::address::Step<'r>],
    add: GlobalId,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    use crate::address::Step;
    let mut found: Option<(Value, Value)> = None;
    for step in run {
        let (from, count) = match step {
            Step::Range { from, count, .. } => (from, *count),
            Step::Cell { index, .. } => (
                index,
                Value::Nat(ctx.cx().region().nat(BigUint::from(1u32))),
            ),
            Step::Field { .. } | Step::Bytes { .. } => return Ok(None),
        };
        let start = match found {
            Some((start, _)) => applied(ctx, add, vec![start, *from])?,
            None => *from,
        };
        found = Some((start, count));
    }
    Ok(found)
}

/// Whether an address that is asked is the address of a candidate, where
/// conversion does not say (`lang.md` 4.6): the goal `Equal` of the two is
/// asked where the statement stands, and then that they are apart. `ty` is
/// their type, a `Pointer`.
pub fn same_address<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Same<'r>> {
    let goal = match same_or_refuted(ctx, asked, held, ty, origin)? {
        Ok(same) => return Ok(same),
        Err(goal) => goal,
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(eq) = builtins.type_con(Known::PreludeEqual) else {
        return Ok(Same::Apart);
    };
    if let Some(not) = builtins.global(Known::PreludeNot) {
        let apart = applied(ctx, not, vec![goal])?;
        if let Asked::Proved(_) = ctx.ask_quietly(&apart, origin)? {
            return Ok(Same::Apart);
        }
    }
    // The doubt is an error only where no other candidate answers, and
    // most often one does: its counterexample is asked where errors are
    // built in full.
    let counterexample = match ctx.errors_in_full() {
        true => {
            let asked_inside = crate::address::written_inside(ctx, asked)?.unwrap_or(*asked);
            let held_inside = crate::address::written_inside(ctx, held)?.unwrap_or(*held);
            counterexample(ctx, &held_inside, &asked_inside, eq, origin)?
        }
        false => {
            ctx.built_short();
            None
        }
    };
    let names = ctx.names();
    Ok(Same::NotKnown(Box::new(Doubt {
        held: ctx.show(held, &names),
        asked: ctx.show(asked, &names),
        counterexample,
        question: (goal, *held),
        limit: None,
    })))
}

/// [`same_address`] up to the goal `Equal` of the two: its answer where the
/// two are apart or one by what is written, or where the goal is proved,
/// waits or runs into a limit; otherwise the goal, which is not proved. A
/// caller that reads only whether the two are one has its answer there.
fn same_or_refuted<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Result<Same<'r>, Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(eq) = builtins.type_con(Known::PreludeEqual) else {
        return Ok(Ok(Same::Apart));
    };
    if let (Some(one), Some(other)) = (placed(ctx, asked)?, placed(ctx, held)?)
        && one.apart(other)
    {
        return Ok(Ok(Same::Apart));
    }
    if apart_by_path(ctx, asked, held, origin)? {
        return Ok(Ok(Same::Apart));
    }
    if crate::address::below_by_a_step(ctx, asked, held)? {
        return Ok(Ok(Same::Below));
    }
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![*ty, *held, *asked]),
    );
    match ctx.ask_quietly(&goal, origin) {
        Ok(Asked::Proved(proof)) => Ok(Ok(Same::Proved(proof))),
        Ok(Asked::Waits(_)) => Ok(Ok(Same::Waits)),
        Ok(Asked::Refuted(_)) => Ok(Err(goal)),
        // A limit kept the question from being decided: the candidate is
        // in doubt, and another proved at the address answers whatever is
        // known of it (`lang.md` 4.6). Where none does, the limit is the
        // error.
        Err(ElabError::Plain(limit)) if limit.code == codes::TERM_TOO_DEEP => {
            let names = ctx.names();
            Ok(Ok(Same::NotKnown(Box::new(Doubt {
                held: ctx.show(held, &names),
                asked: ctx.show(asked, &names),
                counterexample: None,
                question: (goal, *held),
                limit: Some(limit),
            }))))
        }
        Err(error) => Err(error),
    }
}

/// The counterexample of 3.1 to two addresses being one: asked of the
/// innermost arguments where they differ, as the arithmetic writes it.
fn counterexample<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held_inside: &Value<'r>,
    asked_inside: &Value<'r>,
    eq: TypeConId,
    origin: Origin,
) -> Elab<'r, Option<String>> {
    let builtins = *ctx.cx().signature().builtins();
    let (inner_held, inner_asked) = innermost(ctx, held_inside, asked_inside, 0)?;
    Ok(match type_of_value(ctx, &inner_held) {
        Some(inner) => {
            // Two unsigned integers are the same when their numbers are
            // (`lang.md` 2.11).
            let numbers = (
                lus_core::integer::nat_of(ctx.cx(), &inner, &inner_held, 0)?,
                lus_core::integer::nat_of(ctx.cx(), &inner, &inner_asked, 0)?,
                builtins.type_con(Known::PreludeNatural),
            );
            let (inner, inner_held, inner_asked) = match numbers {
                (Some(held), Some(asked), Some(nat)) => (
                    lus_core::make::type_con_value(
                        ctx.cx(),
                        nat,
                        ctx.cx().region().run(Vec::new()),
                    ),
                    held,
                    asked,
                ),
                _ => (inner, inner_held, inner_asked),
            };
            let goal = lus_core::make::type_con_value(
                ctx.cx(),
                eq,
                ctx.cx().region().run(vec![inner, inner_held, inner_asked]),
            );
            match ctx.ask(&goal, origin) {
                Ok(Asked::Refuted(failed)) => {
                    failed.data.iter().find_map(|(name, data)| match data {
                        Data::Map(numbers) if *name == "counterexample" => Some(
                            numbers
                                .iter()
                                .filter_map(|(atom, number)| match number {
                                    Data::Str(number) => Some(format!("`{atom} = {number}`")),
                                    _ => None,
                                })
                                .collect::<Vec<String>>()
                                .join(", "),
                        ),
                        _ => None,
                    })
                }
                _ => None,
            }
        }
        None => None,
    })
}

/// What an address is inside of, read off its form, where that tells it
/// apart from others (`lang.md` 3.2).
#[derive(Clone, Copy)]
enum Placed {
    /// A cell of static memory, by its definition.
    Static(GlobalId),
    /// A constant, in read-only static data, by its definition.
    Constant(GlobalId),
    /// The cell of a local with an address, in the frame.
    Frame,
}

impl Placed {
    /// Whether no address is inside both. Two cells of static memory are
    /// two symbols. A constant is in read-only data, which is no cell of
    /// static memory, and two constants with equal values may share an
    /// address (`lang.md` 2.15). The cell of a local lives in the frame,
    /// and static data is no frame; two cells of locals are not told apart
    /// here.
    fn apart(self, other: Placed) -> bool {
        match (self, other) {
            (Placed::Static(one), Placed::Static(other)) => one != other,
            (Placed::Constant(_), Placed::Constant(_)) | (Placed::Frame, Placed::Frame) => false,
            _ => true,
        }
    }
}

/// What an address is inside of: a cell of static memory, a constant, or
/// the cell of a local with an address. `None` for any other root, a
/// declared value among them, which only the linker places.
fn placed<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<Placed>> {
    let builtins = *ctx.cx().signature().builtins();
    let mut at = ctx.force(at)?;
    for _ in 0..crate::path::MAX_PATH {
        let outer = match &at {
            Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => {
                let cell = ctx.cx().signature().static_cell(*id).is_some();
                return Ok(cell.then_some(Placed::Static(*id)));
            }
            // `x.pointer`, the address of what the cell of a local gave.
            Value::Rigid(Head::Var(level), spine)
                if matches!(spine.as_slice(), [Elim::Proj(CELL_AT, _)]) =>
            {
                return Ok(gave_a_cell(ctx, *level)?.then_some(Placed::Frame));
            }
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &**form {
                FormValue::ConstantRef(id) => return Ok(Some(Placed::Constant(*id))),
                FormValue::Field(base, ..) => *base,
                _ => return Ok(None),
            },
            // A cell, a range, or the same address at another type: each
            // names its base third.
            Value::Rigid(Head::Global(id, ..), spine)
                if Some(*id) == builtins.global(Known::MemoryAtCell)
                    || Some(*id) == builtins.global(Known::MemoryAtOffset)
                    || Some(*id) == builtins.global(Known::MemoryRetype) =>
            {
                match spine.as_slice() {
                    [Elim::App(args)] => match args.get(2) {
                        Some(base) => *base,
                        None => return Ok(None),
                    },
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        at = ctx.force(&outer)?;
    }
    Ok(None)
}

/// Whether the local at that level is what the cell of a local gave: its
/// type holds a frame mark, which only a cell gives (`lang.md` 2.10).
fn gave_a_cell<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> Elab<'r, bool> {
    let Some(local) = ctx.local_at(level) else {
        return Ok(false);
    };
    let Value::TupleTy(fields, _) = ctx.force(&local.ty)? else {
        return Ok(false);
    };
    let store = ctx.cx().store();
    let frame = store
        .telescope(fields.telescope)
        .and_then(|binders| binders.get(CELL_FRAME as usize))
        .and_then(|binder| match store.term(binder.ty) {
            Some(Term::Form(form)) => store.form(form),
            _ => None,
        });
    Ok(matches!(frame, Some(Form::Frame(_))))
}

/// The innermost arguments at which two values differ: both are one name of
/// the library applied to as many arguments, of which exactly one pair does
/// not convert, and so on inwards.
fn innermost<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
    rec: u32,
) -> Elab<'r, (Value<'r>, Value<'r>)> {
    let whole = (*one, *other);
    if rec > 16 {
        return Ok(whole);
    }
    let (left, right) = (ctx.force(one)?, ctx.force(other)?);
    let (Some((left, left_args)), Some((right, right_args))) =
        (Former::of(&left), Former::of(&right))
    else {
        return Ok(whole);
    };
    if left != right || left_args.len() != right_args.len() {
        return Ok(whole);
    }
    let mut differ = Vec::new();
    for (mine, theirs) in left_args.iter().zip(right_args.iter()) {
        if !crate::call::converts_as_is(ctx, mine, theirs)? {
            differ.push((*mine, *theirs));
        }
    }
    match differ.as_slice() {
        [(mine, theirs)] => innermost(ctx, mine, theirs, rec.saturating_add(1)),
        _ => Ok(whole),
    }
}

/// The type of a value where the checker stands, when the core reads it.
pub(crate) fn type_of_value<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Option<Value<'r>> {
    let term = ctx.quote(value).ok()?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    lus_core::check::typing::type_of(cx, levels, &mut locals, term).ok()
}

/// Whether a use of an access gave it back at the same address: a read, a
/// write and a move of the checker do, and so does a pattern that takes
/// apart what holds it. Such a use is not where the access went.
pub fn gives_back(by: Option<&crate::ctx::By>) -> bool {
    by.is_none_or(|by| by.back)
}

/// The calls of the library that take a token and give it back at its
/// address: a read, a write, the moves of the checker, and what the checker
/// states of a token, which takes it and gives it back as it was
/// (`lang.md` 2.10 and 4.6).
const GIVES_BACK: &[Known] = &[
    Known::MemoryRead,
    Known::MemoryReadAt,
    Known::MemoryWrite,
    Known::MemoryWriteAt,
    Known::MemoryMoveOut,
    Known::MemoryMoveOutAt,
    Known::MemoryForget,
    Known::MemoryForgetAt,
    Known::MemoryCut,
    Known::MemoryMend,
    Known::MemoryAsCell,
    Known::MemoryAsArray,
    Known::MemorySplitPart,
    Known::MemoryJoinPart,
    Known::MemorySplitAllocation,
    Known::MemoryJoinAllocation,
    Known::MemorySpread,
    Known::MemoryGather,
    Known::MemoryPlaced,
    Known::MemoryBounded,
    Known::MemoryBelowFrozen,
    Known::PreludeFullContentIsInitializedFilledValue,
    Known::InvariantSplitStake,
    Known::InvariantJoinStake,
    Known::DeviceRead,
    Known::DeviceWrite,
    Known::DeviceSplitDevice,
    Known::DeviceJoinDevice,
    Known::DeviceCutDevice,
    Known::DeviceMendDevice,
    Known::DeviceAsCellDevice,
    Known::DeviceAsArrayDevice,
    Known::AtomicSplitSeen,
    Known::AtomicJoinSeen,
];

/// Whether a call of `global` gives a token it takes back at its address.
pub fn gives_back_global<'r>(ctx: &Ctx<'_, 'r>, global: GlobalId) -> bool {
    let builtins = ctx.cx().signature().builtins();
    GIVES_BACK
        .iter()
        .any(|known| builtins.global(*known) == Some(global))
}

/// LUS4008: no candidate is proved at the address that is asked, and one is
/// not proved apart from it (`lang.md` 4.6).
pub fn not_known<'r>(ctx: &Ctx<'_, 'r>, request: &Request<'r>, doubt: &Doubt<'r>) -> ElabError<'r> {
    let Doubt {
        held,
        asked,
        counterexample,
        limit,
        ..
    } = doubt;
    if let Some(limit) = limit {
        return ElabError::Plain(limit.clone());
    }
    let message = match counterexample {
        Some(found) => format!("I do not know that `{held}` is `{asked}`: {found}"),
        None => format!("I do not know that `{held}` is `{asked}`"),
    };
    let mut diagnostic = Diagnostic::new(
        codes::INDICES_NEITHER_EQUAL_NOR_APART,
        ctx.loc(request.origin),
        message,
    )
    .with_data("binder", Data::str(&request.name))
    .with_data("asked", Data::str(asked))
    .with_data("held", Data::str(held));
    if let Some(found) = counterexample {
        diagnostic = diagnostic.with_data("counterexample", Data::str(found));
    }
    ElabError::of(diagnostic)
}

/// What stands between a request for an `Access` and the candidate that its
/// address chose (`lang.md` 4.6).
#[derive(Clone)]
pub enum Trouble {
    /// `.Uninitialized` is asked and the candidate holds a content of class `free`:
    /// the content is forgotten first.
    Forget,
    /// `.Uninitialized` is asked of a variant whose content states its
    /// constructor: it is cut first, and mended to `.Uninitialized` from its
    /// fields, emptied or forgotten.
    Emptied,
    /// The contents differ: the two, as a message writes them, and where
    /// the two are written the same, the field they differ in.
    Content(String, String, Option<Differs>),
    /// A part is asked that is not the part held.
    Part,
    /// The cells of an array are asked and the array is `.Uninitialized`: it is
    /// that many cells that are `.Uninitialized` (`spread` of `memory.lus`).
    Spread,
    /// An array is asked `.Uninitialized` and each of its cells is: the other
    /// way (`gather`).
    Gather,
    /// The cells of an array of a type of class `free` are asked `.Uninitialized`:
    /// each cell that is full is forgotten (`forget_at`). The two contents
    /// are what the error shows where the cells are not known one by one.
    ForgetCells(String, String),
    /// `.Uninitialized` is asked and the candidate holds a value used once, which
    /// nothing may forget: the type of the cell, as a message writes it.
    CannotDie(String),
    /// `.Initialized` of a value is asked and the candidate holds a content that is
    /// no constructor, which is brought to that form first. The two
    /// contents, as a message writes them.
    Open(String, String),
    /// `.Initialized` of a value is asked and the candidate holds a content that is
    /// no constructor and is not known to be full: the content, as a
    /// message writes it.
    NotFull(String),
}

/// An argument of a request for an `Access` after its address, the content
/// or the part, against the candidate's: the same by conversion, open, or
/// proved equal, and then the token is cast. `None` when it still mentions
/// an unknown.
pub enum Rest4 {
    /// The candidate has it.
    Yes,
    /// It is proved equal: the proof.
    Cast(Along),
    /// It still mentions an unknown.
    Waits,
    /// It differs.
    Differs,
}

/// The proof a token is cast along, where an argument of its type is proved
/// the one asked (`lang.md` 3.4 and 4.6).
#[derive(Clone, Copy)]
pub enum Along {
    /// The equation between the two arguments, at the type of the argument.
    Argument(TermId),
    /// The equation between the lists two full contents of an array hold,
    /// at `List(Content(T))`. The content of an array is an erased array,
    /// so the token is cast along the equation between the two arrays
    /// (`lang.md` 2.10).
    Cells(TermId),
    /// The equation between the count a range of an array is held at and
    /// the count asked, at `Natural`. The content of the range owes its
    /// length at the count it is read at, so the token is cast along the
    /// tuple of the count and of that length (`lang.md` 3.2).
    Count(TermId),
}

/// Compares one argument that a request fixes with the candidate's, by
/// conversion and then by the goal `Equal` of the two. Two full contents of an
/// array are compared as the lists they hold: a list has a length that 3.1
/// reads, and a variable that stands for the content of an array has none
/// by itself (`lang.md` 2.10).
pub fn same_by_proof<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Rest4> {
    if crate::call::converts_as_is(ctx, asked, held)? {
        return Ok(Rest4::Yes);
    }
    // Two constructors are never the same value: `.Uninitialized` is no `.Initialized`.
    if let (Value::Ctor(one, ..), Value::Ctor(other, ..)) = (ctx.force(asked)?, ctx.force(held)?)
        && one != other
    {
        return Ok(Rest4::Differs);
    }
    if !crate::equal_types::is_known(ctx, asked)? || !crate::equal_types::is_known(ctx, held)? {
        return Ok(Rest4::Waits);
    }
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(Rest4::Differs);
    };
    let (goal, cells) = match cells_of_contents(ctx, ty, held, asked)? {
        Some((list, from, to)) => (vec![list, from, to], true),
        None => (vec![*ty, *held, *asked], false),
    };
    let goal = lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(goal));
    Ok(match ctx.ask_quietly(&goal, origin)? {
        Asked::Proved(proof) if cells => Rest4::Cast(Along::Cells(proof)),
        Asked::Proved(proof) => Rest4::Cast(Along::Argument(proof)),
        Asked::Waits(_) => Rest4::Waits,
        Asked::Refuted(_) => Rest4::Differs,
    })
}

/// The lists that two full contents of an array hold, and the type of the
/// two, `List(Content(T))`: `ty` is the type of the contents. `None` for
/// the contents of a cell that is no array, and for one that is not full.
pub(crate) fn cells_of_contents<'r>(
    ctx: &Ctx<'_, 'r>,
    ty: &Value<'r>,
    from: &Value<'r>,
    to: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(content), Some(list)) = (
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeList),
    ) else {
        return Ok(None);
    };
    let Value::TypeCon(id, args, ..) = ctx.force(ty)? else {
        return Ok(None);
    };
    let [cell] = &*args else {
        return Ok(None);
    };
    if id != content {
        return Ok(None);
    }
    let Value::Array(parts) = ctx.force(cell)? else {
        return Ok(None);
    };
    let (Some(from), Some(to)) = (held_value(ctx, from)?, held_value(ctx, to)?) else {
        return Ok(None);
    };
    let held =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![parts.0]));
    let list = lus_core::make::type_con_value(ctx.cx(), list, ctx.cx().region().run(vec![held]));
    Ok(Some((list, from, to)))
}

/// What stands between a request and the candidate its address chose, for
/// the content: forgetting where `.Uninitialized` is asked of a content of class
/// `free`, and LUS3002 with the two contents otherwise.
pub fn content_trouble<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
) -> Elab<'r, Trouble> {
    if is_uninit(ctx, asked)? && held_value(ctx, held)?.is_some() {
        // A variant whose content states its constructor is emptied field by
        // field: it is cut, and mended to `.Uninitialized` (`lang.md` 2.10, 4.6).
        if lus_core::check::tokens::variant(ctx.cx(), cell, 0)?
            && matches!(
                lus_core::check::tokens::stated_arm(ctx.cx(), cell, (held, None), 0)?,
                Some(Some(_))
            )
        {
            return Ok(Trouble::Emptied);
        }
        match crate::roles::class_here(ctx, cell)? {
            Class4::Many => return Ok(Trouble::Forget),
            // A value used once is never forgotten, so a cell that holds one
            // cannot be emptied (`lang.md` 1.1, 2.10). An array goes cell by
            // cell, below.
            Class4::One | Class4::Tracked if !matches!(ctx.force(cell)?, Value::Array(_)) => {
                let names = ctx.names();
                return Ok(Trouble::CannotDie(ctx.show(cell, &names)));
            }
            _ => {}
        }
    }
    let names = ctx.names();
    let shown = (ctx.show(held, &names), ctx.show(asked, &names));
    // An array is `.Uninitialized`, or the list of the contents of its cells, and
    // the checker goes from one to the other (`lang.md` 2.10).
    if let Value::Array(parts) = ctx.force(cell)? {
        let empty = empty_cells(ctx, &parts.0, &parts.1)?;
        let asked_cells = held_value(ctx, asked)?;
        let held_cells = held_value(ctx, held)?;
        if is_uninit(ctx, held)?
            && ctx.force(asked).is_ok_and(|v| matches!(v, Value::Ctor(..)))
            && asked_cells.is_some()
        {
            return Ok(Trouble::Spread);
        }
        if is_uninit(ctx, asked)?
            && let Some(cells) = &held_cells
            && crate::call::converts_as_is(ctx, cells, &empty)?
        {
            return Ok(Trouble::Gather);
        }
        if let (Some(wanted), Some(_)) = (&asked_cells, &held_cells)
            && crate::equal_types::is_known(ctx, wanted)?
            && crate::call::converts_as_is(ctx, wanted, &empty)?
            && crate::roles::class_here(ctx, &parts.0)? == Class4::Many
        {
            return Ok(Trouble::ForgetCells(shown.0, shown.1));
        }
    }
    // A message writes no erased field of a record, so two contents that
    // differ in one alone are written the same: the field is named.
    let differs = match shown.0 == shown.1 {
        true => differing_field(ctx, held, asked)?,
        false => None,
    };
    Ok(Trouble::Content(shown.0, shown.1, differs))
}

/// The field two contents of one constructor differ in, as a message
/// names it.
#[derive(Clone)]
pub struct Differs {
    /// The name of the field.
    field: String,
    /// What the cell holds in it.
    held: String,
    /// What is asked of it.
    asked: String,
}

/// The first field, erased ones included, in which two contents `.Initialized`
/// of one constructor differ, by conversion.
fn differing_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: &Value<'r>,
    asked: &Value<'r>,
) -> Elab<'r, Option<Differs>> {
    let (Some(held), Some(asked)) = (held_value(ctx, held)?, held_value(ctx, asked)?) else {
        return Ok(None);
    };
    let (Value::Ctor(one, held, ..), Value::Ctor(other, asked, ..)) =
        (ctx.force(&held)?, ctx.force(&asked)?)
    else {
        return Ok(None);
    };
    if one != other {
        return Ok(None);
    }
    let fields = ctx
        .cx()
        .signature()
        .ctor(one)
        .ok_or(CoreError::BadId)?
        .own_fields;
    let names: Vec<Name> = ctx
        .cx()
        .store()
        .telescope(fields)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.name)
        .collect();
    // The arguments of a constructor are the parameters of its type, then
    // its fields.
    let first = held.len().saturating_sub(names.len());
    for ((name, left), right) in names
        .iter()
        .zip(held.iter().skip(first))
        .zip(asked.iter().skip(first))
    {
        if crate::call::converts_as_is(ctx, left, right)? {
            continue;
        }
        let shown = ctx.names();
        return Ok(Some(Differs {
            field: ctx.text_of(*name),
            held: ctx.show(left, &shown),
            asked: ctx.show(right, &shown),
        }));
    }
    Ok(None)
}

/// `[.Uninitialized; n]` at the type of the cells of an array of `elem`.
pub(crate) fn empty_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    count: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(replicate), Some(content), Some(uninit)) = (
        builtins.global(Known::PreludeReplicate),
        builtins.type_con(Known::PreludeContent),
        builtins.ctor(Known::PreludeContentUninitialized),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![*elem]));
    let empty = lus_core::make::ctor_value(ctx.cx(), uninit, ctx.cx().region().run(vec![*elem]));
    applied(ctx, replicate, vec![cell, *count, empty])
}

/// The error of a request whose address chose a candidate that something
/// else keeps from answering.
pub fn in_the_way<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (root, steps): (Lvl, &[(u32, Name)]),
    text: &str,
    trouble: &Trouble,
) -> ElabError<'r> {
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    match trouble {
        Trouble::Forget => ElabError::Move(Box::new(crate::moves::Move {
            kind: crate::moves::Kind::Forget {
                token: crate::moves::Token {
                    root,
                    steps: steps.to_vec(),
                },
            },
            at: request.origin,
            binder: name.clone(),
            otherwise: Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!("`{text}` holds a value, and `{name}` asks its cell `.Uninitialized`"),
            )
            .with_data("binder", Data::str(name)),
        })),
        Trouble::Emptied => ElabError::Move(Box::new(crate::moves::Move {
            kind: crate::moves::Kind::Cut {
                token: crate::moves::Token {
                    root,
                    steps: steps.to_vec(),
                },
                to: None,
            },
            at: request.origin,
            binder: name.clone(),
            otherwise: Diagnostic::new(
                codes::NO_ACCESS_HERE,
                loc,
                format!("`{text}` holds a value, and `{name}` asks its cell `.Uninitialized`"),
            )
            .with_data("binder", Data::str(name)),
        })),
        Trouble::Open(held, asked) => ElabError::Move(Box::new(crate::moves::Move {
            kind: crate::moves::Kind::OpenContent {
                token: crate::moves::Token {
                    root,
                    steps: steps.to_vec(),
                },
            },
            at: request.origin,
            binder: name.clone(),
            otherwise: Diagnostic::new(
                codes::EQUALITY_HOLE_FAILS,
                loc,
                format!(
                    "`{name}` asks the cell to hold `{asked}`, and `{text}` says it holds `{held}`"
                ),
            )
            .with_data("left", Data::str(held))
            .with_data("right", Data::str(asked)),
        })),
        Trouble::NotFull(held) => ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                loc,
                format!(
                    "`{text}` is not known to be full: `{name}` asks a value in the cell, and \
                     it holds `{held}`"
                ),
            )
            .with_data("path", Data::str(text))
            .with_data("content", Data::str(held)),
        ),
        Trouble::Content(held, asked, differs) => {
            let mut message = format!(
                "`{name}` asks the cell to hold `{asked}`, and `{text}` says it holds `{held}`"
            );
            if let Some(differs) = differs {
                message.push_str(&format!(
                    ": they differ in `{}`, which is not written, where it asks `{}` and holds `{}`",
                    differs.field, differs.asked, differs.held
                ));
            }
            let mut diagnostic = Diagnostic::new(codes::EQUALITY_HOLE_FAILS, loc, message)
                .with_data("left", Data::str(held))
                .with_data("right", Data::str(asked));
            if let Some(differs) = differs {
                diagnostic = diagnostic.with_data(
                    "difference",
                    Data::Map(vec![
                        ("field".to_string(), Data::str(differs.field.clone())),
                        ("left".to_string(), Data::str(differs.held.clone())),
                        ("right".to_string(), Data::str(differs.asked.clone())),
                    ]),
                );
            }
            ElabError::of(diagnostic)
        }
        Trouble::CannotDie(ty) => {
            let what = match request.callee.as_deref() {
                Some(callee) if callee.contains("deallocate") => {
                    "freeing_appends_cell_to_free_chain"
                }
                _ => "emptied",
            };
            ElabError::of(
                Diagnostic::new(
                    codes::CELL_CANNOT_DIE,
                    loc,
                    format!("`{text}` holds a `{ty}`: it cannot be {what}"),
                )
                .with_data("path", Data::str(text))
                .with_data("type", Data::str(ty.clone())),
            )
        }
        // A part that is not the one asked is the search's to split or
        // to join.
        Trouble::Part => ElabError::Core(CoreError::Malformed),
        Trouble::Spread | Trouble::Gather | Trouble::ForgetCells(..) => {
            let token = crate::moves::Token {
                root,
                steps: steps.to_vec(),
            };
            let (held, asked) = match trouble {
                Trouble::ForgetCells(held, asked) => (held.clone(), asked.clone()),
                _ => (text.to_string(), name.clone()),
            };
            let otherwise = Diagnostic::new(
                codes::EQUALITY_HOLE_FAILS,
                loc,
                format!(
                    "`{name}` asks the cell to hold `{asked}`, and `{text}` says it holds `{held}`"
                ),
            )
            .with_data("left", Data::str(held))
            .with_data("right", Data::str(asked));
            ElabError::Move(Box::new(crate::moves::Move {
                kind: match trouble {
                    Trouble::Spread => crate::moves::Kind::Spread { token },
                    Trouble::Gather => crate::moves::Kind::Gather { token },
                    _ => crate::moves::Kind::ForgetCells { token },
                },
                at: request.origin,
                binder: name.clone(),
                otherwise,
            }))
        }
    }
}

/// Forgets the content of a token in front of what `body` makes: a call of
/// `forget` of `memory.lus`, which takes the access and gives it back empty
/// (`lang.md` 2.10 and 4.6). `made` is the move that asks it.
pub fn forget<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &crate::moves::Move<'r>,
    token: &crate::moves::Token,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(forget), Some(access)) = (
        builtins.global(Known::MemoryForget),
        builtins.global(Known::MemoryAccess),
    ) else {
        return Err(ElabError::of(made.otherwise.clone()));
    };
    let origin = made.at;
    let Some(local) = ctx.local_at(token.root).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut term = var(ctx, token.root, origin)?;
    let mut value = Value::var(token.root);
    let mut ty = local.ty;
    for (number, name) in &token.steps {
        let forced = ctx.force(&ty)?;
        let found = crate::path::fields_of(ctx, &forced, &value)?
            .and_then(|fields| fields.into_iter().find(|field| field.number == *number))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        term = ctx.add(Term::Proj(term, *number, *name), origin);
        value = lus_core::eval::project(ctx.cx(), value, *number, *name)?;
        ty = found.ty;
    }
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let [cell, at, content, part] = args.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    if !is_whole(ctx, part)? {
        let place = crate::tokens::path_text(ctx, token.root, &token.steps);
        return Err(crate::moves::forgets_below_whole(ctx, made, &place, part));
    }
    crate::tokens::used_by(ctx, term, ctx.loc(origin), "forget");
    let mut written = Vec::with_capacity(4);
    for part in [cell, at, content] {
        written.push(ctx.quote(part)?);
    }
    written.push(term);
    let head = ctx.add_mention(lus_core::make::Head::Global(forget), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&written);
    let call = ctx.add(Term::App(head, range), origin);
    let result = applied(ctx, forget, vec![*cell, *at, *content, value])?;
    // The result of a declared function is read off its type.
    let result = match ctx.force(&result)? {
        Value::Rigid(..) => {
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            lus_core::check::typing::type_of(cx, levels, &mut locals, call)?
        }
        other => other,
    };
    let here = ctx.locals_len();
    let name = local.name;
    let result_term = ctx.quote(&result)?;
    ctx.push_bound(None, name, result, None);
    let made = body(ctx);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        result_term,
        Written::None,
        call,
        made?,
        origin,
    ))
}

// ---- the moves that answer a request ---------------------------------------------------
//
// Each of the following is one thing the checker does to the tokens in scope
// to answer a request (`lang.md` 4.6), with the one place it is done from.

/// Looks at a request for an `Access` or a `Device` that no candidate
/// answers, and says which move of the checker answers it: a cut or a mend
/// by field, by range or by cell; for an `Access` also a move between a
/// cell and its bytes, or a read through a `Frozen` (`lang.md` 4.6). `held`
/// are the tokens in scope that were not used, and `otherwise` the error of
/// the request where no move answers it.
pub fn pieces<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    held: &[crate::tokens::Unused<'r>],
    otherwise: &Diagnostic,
) -> Elab<'r, ()> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(record) = crate::moves::at_record(ctx, asked)? else {
        return Ok(());
    };
    let taken = record.taken;
    // The address as it is written: a cell, `at_cell`, is read by its name.
    let at = crate::address::written(ctx, &record.at)?;
    // A move is written from what the request fixes: an address that still
    // mentions an unknown says nothing yet.
    if !crate::equal_types::is_known(ctx, &at)? {
        return Ok(());
    }
    let stop = |kind: crate::moves::Kind<'r>| -> Elab<'r, ()> {
        Err(ElabError::Move(Box::new(crate::moves::Move {
            kind,
            at: request.origin,
            binder: request.name.clone(),
            otherwise: otherwise.clone(),
        })))
    };
    // The tokens of the former asked, each with the type of its cell and
    // its address, and the shells.
    let mut tokens = Vec::new();
    let mut shells = Vec::new();
    for token in held {
        let Some(found) = crate::moves::at_record(ctx, &token.ty)? else {
            if let Some(shell) = builtins.global(Known::MemoryShell)
                && let Some(found) = arguments_of(ctx, &token.ty, shell, SHELL_ARITY)?
                && let Some(address) = found.get(1)
            {
                shells.push((ctx.force(address)?, token));
            }
            continue;
        };
        if found.taken == taken {
            tokens.push((found.cell, ctx.force(&found.at)?, token));
        }
    }
    // A cell held at the some-type where the full type is asked, or at the
    // full type where the some-type is, is taken at the other: an empty one
    // at any values, a full one at the values its content packs (`lang.md`
    // 2.10).
    if record.content.is_some() {
        for (cell, address, token) in &tokens {
            if !crate::call::converts_as_is(ctx, address, &at)? {
                continue;
            }
            let held = crate::moves::at_record(ctx, &token.ty)?.and_then(|held| held.content);
            let Some(content) = held else {
                continue;
            };
            if let Some((some, params)) =
                taken_between(ctx, cell, &content, &record.cell, request.origin)?
            {
                return stop(crate::moves::Kind::Empty {
                    token: crate::moves::Token::of(token),
                    some,
                    params,
                });
            }
        }
    }
    match &record.content {
        // A request at the address of a record whose shell is in scope
        // mends the record from its shell and its fields.
        Some(content) => {
            let at_ty = ref_of(ctx, record.cell)?;
            for (address, token) in &shells {
                if at_this_address(ctx, &at, address, &at_ty, request.origin)?.is_some() {
                    let content = ctx.force(content)?;
                    let (asked, params) = match crate::equal_types::is_known(ctx, &content)? {
                        true => (Some(content), Vec::new()),
                        false => (None, params_asked(ctx, &record.cell, &content)?),
                    };
                    let spelled =
                        asked.is_none() && crate::moves::spells_a_constructor(ctx, &content)?;
                    return stop(crate::moves::Kind::Mend(crate::moves::Mended::Access {
                        shell: crate::moves::Token::of(token),
                        asked,
                        params,
                        spelled,
                    }));
                }
            }
        }
        // A request at the address of a record that was cut mends the
        // record from the `Device`s of its fields.
        None => {
            let addresses: Vec<Value> = tokens.iter().map(|(_, at, _)| *at).collect();
            if field_of_any(ctx, &addresses, &at)? {
                return stop(crate::moves::Kind::Mend(crate::moves::Mended::Device {
                    at,
                }));
            }
        }
    }
    // An address is one path (`lang.md` 2.10 and 4.6), and the token that
    // covers it is cut from the outside in. Each step above the address
    // asked is looked at, nearest first. A record whose token is held is
    // cut by field. A record or an array that is a cell or a range of an
    // array is cut out of the token that covers it, by range and by cell.
    // The bytes of what is there, held, are it first. A token held at an
    // array or at a cell covers the address, and the moves at the address
    // cut it there.
    let mut current = at;
    // How the step looked at was reached: from a field of it, or not.
    let mut reached: Option<bool> = None;
    for _ in 0..crate::path::MAX_PATH {
        match reached {
            Some(true) => {
                if let Some((token, cast)) = held_here(ctx, &tokens, &current, request.origin)? {
                    return stop(crate::moves::Kind::Cut {
                        token: crate::moves::Token::of(token),
                        to: cast.then_some(current),
                    });
                }
            }
            // A token at an array, named as the array is written, covers
            // the address, and the moves at the address cut it there.
            Some(false) => {
                let mut here = false;
                for (_, address, _) in &tokens {
                    if crate::call::converts_as_is(ctx, address, &current)? {
                        here = true;
                        break;
                    }
                }
                if here {
                    break;
                }
            }
            None => {}
        }
        let step = crate::address::step(ctx, &current)?;
        let in_array = matches!(
            step,
            Some(crate::address::Step::Range { .. } | crate::address::Step::Cell { .. })
        );
        if reached.is_some() {
            if in_array
                && let Some(kind) =
                    crate::moves::array_move(ctx, taken, &current, held, request.origin)?
            {
                return stop(kind);
            }
            // The bytes of a record that are held are the record first.
            if taken == crate::moves::Taken::Access
                && reached == Some(true)
                && let Some(kind) =
                    crate::moves::bytes_move(ctx, &current, held, false, request.origin)?
            {
                return stop(kind);
            }
        }
        let next = match &step {
            None => break,
            Some(_) if in_array => match crate::moves::array_root(ctx, &current)? {
                Some(root) => root,
                None => break,
            },
            Some(
                crate::address::Step::Field { base, .. } | crate::address::Step::Bytes { base },
            ) => crate::address::written(ctx, base)?,
            Some(_) => break,
        };
        reached = Some(matches!(step, Some(crate::address::Step::Field { .. })));
        current = next;
    }
    // A request at a cell or at a range of an array cuts the token that
    // covers it, and a request at the array mends its pieces. A `Device` is
    // cut and mended as an access is, and has no bytes to go through and no
    // `Frozen` to read (`lang.md` 4.2 and 4.6).
    let Some(content) = &record.content else {
        if let Some(kind) = crate::moves::array_move(ctx, taken, &at, held, request.origin)? {
            return stop(kind);
        }
        return Ok(());
    };
    let ends = request
        .callee
        .as_deref()
        .is_some_and(|callee| callee.starts_with(END_OF));
    // A request at the bytes of a cell takes the access to the cell as the
    // access to its bytes, and a request at a cell whose bytes are held
    // takes them as the access to the cell. One that asks the cell empty,
    // and the end of the cell, read no byte: the bytes are forgotten.
    let empties = ends || is_uninit(ctx, content)?;
    if let Some(kind) = crate::moves::bytes_move(ctx, &at, held, empties, request.origin)? {
        return stop(kind);
    }
    // A request at a cell over a range of bytes cuts the access that
    // covers the range first, as a request at the range does.
    if let Some(raw) = crate::moves::bytes_under(ctx, &at)?
        && let Some(kind) = crate::moves::array_move(ctx, taken, &raw, held, request.origin)?
    {
        return stop(kind);
    }
    // A request at a cell or at a range of an array cuts the access that
    // covers it, and a request at the array mends its pieces.
    if let Some(kind) = crate::moves::array_move(ctx, taken, &at, held, request.origin)? {
        return stop(kind);
    }
    // A request that only reads is answered by a `Frozen` at its address:
    // it asks any part, and what is read through is frozen again. A request
    // that fixes the part changes what it takes, and no `Frozen` answers it.
    // The end of a cell is no read.
    if let Some(frozen) = builtins.global(Known::MemoryFrozen)
        && !ends
        && crate::tokens::open_access(ctx, request)?.is_some()
    {
        // The `Frozen` of a record answers for a field of it, at any depth:
        // the access it gives is cut by field as any access is.
        // And the `Frozen` of an array for a cell of it.
        let mut asked = vec![at];
        let mut inner = at;
        loop {
            // A cell is read as it is written, or as an equation in scope
            // says it is: the address `index` gives is a local known so
            // (`lang.md` 2.10).
            let base = match field_base(&inner) {
                Some(record) => record,
                None => {
                    let cell = crate::address::written_inside(ctx, &inner)?.unwrap_or(inner);
                    match cell_of(ctx, &cell)? {
                        Some((array, _)) => array,
                        None => break,
                    }
                }
            };
            inner = ctx.force(&base)?;
            asked.push(inner);
        }
        // An address loaded from a table computes to the entry the index
        // picks, a `match` on the index, while the equations in scope speak
        // of the local that holds it: 3.2 reads the address as written too
        // (`lang.md` 2.15).
        asked.push(record.at);
        // A `Frozen` is a fact the search reads: an erased variable first,
        // then a field of a value in scope at any depth, as `found.frozen`
        // of a result bound whole (`lang.md` 2.15 and 4.6). The fields are
        // walked only where no variable answers.
        let locals: Vec<crate::tokens::Unspent<'r>> = ctx
            .locals()
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| crate::tokens::Unspent {
                root: local.level,
                steps: Vec::new(),
                ty: local.ty,
            })
            .collect();
        if let Some(token) = frozen_among(ctx, frozen, locals, &asked, request.origin)? {
            return stop(crate::moves::Kind::Thaw { frozen: token });
        }
        let fields: Vec<crate::tokens::Unspent<'r>> = crate::tokens::every_value(ctx, frozen)?
            .into_iter()
            .filter(|value| {
                !value.steps.is_empty()
                    && ctx
                        .local_at(value.root)
                        .is_some_and(|local| local.kind.binds())
            })
            .collect();
        if let Some(token) = frozen_among(ctx, frozen, fields, &asked, request.origin)? {
            return stop(crate::moves::Kind::Thaw { frozen: token });
        }
    }
    Ok(())
}

/// The token of the request's former held at `at`, and whether it is
/// there by a proof that the two addresses are one.
fn held_here<'t, 'r>(
    ctx: &mut Ctx<'_, 'r>,
    tokens: &[(Value<'r>, Value<'r>, &'t crate::tokens::Unused<'r>)],
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(&'t crate::tokens::Unused<'r>, bool)>> {
    for (pointed, address, token) in tokens {
        let ty = ref_of(ctx, *pointed)?;
        if let Some(cast) = at_this_address(ctx, at, address, &ty, origin)? {
            return Ok(Some((token, cast)));
        }
    }
    Ok(None)
}

/// The last of `facts` that is a `Frozen` at one of the addresses `asked`:
/// by conversion, or by a proof that the two are one, along which the
/// access it gives is cast (`lang.md` 4.6).
fn frozen_among<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frozen: GlobalId,
    facts: Vec<crate::tokens::Unspent<'r>>,
    asked: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Option<crate::moves::Token>> {
    for crate::tokens::Unspent {
        root: level,
        steps,
        ty,
    } in facts.into_iter().rev()
    {
        let Some(found) = arguments_of(ctx, &ty, frozen, 3)? else {
            continue;
        };
        let Some(address) = found.get(1) else {
            continue;
        };
        for one in asked {
            let answers = crate::call::converts_as_is(ctx, address, one)?
                || match type_of_value(ctx, one) {
                    Some(ty) => at_this_address(ctx, one, address, &ty, origin)?.is_some(),
                    None => false,
                };
            if answers {
                return Ok(Some(crate::moves::Token { root: level, steps }));
            }
        }
    }
    Ok(None)
}

/// The parameters that the type of a cell leaves out, as a content that is
/// asked of it fixes them (`lang.md` 2.3 and 2.10): the type of the value
/// that is asked says them where the value itself is still to be found.
/// `None` for one the request does not fix, and nothing for a cell whose
/// type leaves nothing out.
fn params_asked<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
) -> Elab<'r, Vec<Option<Value<'r>>>> {
    let Value::TupleTy(closure, _) = ctx.force(cell)? else {
        return Ok(Vec::new());
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if !lus_core::check::tokens::is_some_type(ctx.cx(), &binders) {
        return Ok(Vec::new());
    }
    let Some(value) = held_value(ctx, content)? else {
        return Ok(Vec::new());
    };
    let Value::Tuple(_, entries) = ctx.force(&value)? else {
        return Ok(Vec::new());
    };
    let Some((_, left)) = entries.split_last() else {
        return Ok(Vec::new());
    };
    let mut params = Vec::with_capacity(left.len());
    for one in left {
        // Each is kept as it is written: a call that is stuck stays the
        // call, which is what an equation in scope speaks of.
        params.push(match crate::equal_types::is_known(ctx, one)? {
            true => Some(*one),
            false => None,
        });
    }
    Ok(params)
}

/// Whether a token at `held` is at the address `asked`: by conversion,
/// which is `Some(false)`, or by a proof the token is cast along, which is
/// `Some(true)`.
pub(crate) fn at_this_address<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<bool>> {
    if crate::call::converts_as_is(ctx, asked, held)? {
        return Ok(Some(false));
    }
    if !crate::equal_types::is_known(ctx, held)? {
        return Ok(None);
    }
    // Two addresses of two types are two addresses.
    let held_ty = type_of_value(ctx, held);
    match held_ty {
        Some(held_ty) if crate::call::converts_as_is(ctx, &held_ty, ty)? => {}
        _ => return Ok(None),
    }
    Ok(same_or_proved(ctx, asked, held, ty, origin)?.map(|proof| proof.is_some()))
}

/// Whether the address `held` is the address `asked`, of type `ty`: by
/// conversion, which is `Some(None)`, or by a proof that the two are one,
/// which is given (`lang.md` 3.2 and 4.6). Each test of a token at an
/// address is this, after what that test asks of the token first.
pub(crate) fn same_or_proved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Option<TermId>>> {
    if crate::call::converts_as_is(ctx, asked, held)? {
        return Ok(Some(None));
    }
    // Only a proof answers here: that the two are apart, or why they are
    // not known to be one, is read by nobody.
    Ok(match same_or_refuted(ctx, asked, held, ty, origin)? {
        Ok(Same::Proved(proof)) => Some(Some(proof)),
        _ => None,
    })
}

/// The address of the array and the index, when an address is written as
/// that of a cell of an array: `at_cell(at, i)`.
fn cell_of<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    crate::address::cell_parts(ctx, at)
}

/// Whether one of `addresses` is the address of a field of the record at
/// `at`, at any depth.
pub(crate) fn field_of_any<'r>(
    ctx: &mut Ctx<'_, 'r>,
    addresses: &[Value<'r>],
    at: &Value<'r>,
) -> Elab<'r, bool> {
    for address in addresses {
        let mut same =
            |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| crate::call::converts_as_is(ctx, base, at);
        let through = crate::address::Through::Fields;
        if crate::address::above(ctx, address, through, &mut same)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The address of the record, when an address is that of a field of it.
pub(crate) fn field_base<'r>(at: &Value<'r>) -> Option<Value<'r>> {
    let Value::Rigid(Head::Form(form), spine) = at else {
        return None;
    };
    match (&**form, spine.is_empty()) {
        (FormValue::Field(base, ..), true) => Some(*base),
        _ => None,
    }
}

/// A `Pointer` of a cell of a some-type where a `Pointer` of the full type is asked
/// (`lang.md` 2.10, 3.4): the view of that address at the parameters an
/// access to it states, `View(address, access)`. The access is a token in
/// scope whose content is `.Initialized(value)`; it is only mentioned, and stays
/// where it is. `None` where the two types are no such pair, where no access
/// to the address states its content, or where the view is not of the type
/// asked: the mismatch is then reported as it would be.
///
/// # Cost
///
/// One force of each type, then a read of the locals in scope from the
/// innermost: for each token, one force of its type and, where it is an
/// access with a content `.Initialized`, one unification of its address with this
/// one, under a checkpoint. The first that fits is typed by
/// `lus_core::check::tokens::form_type` and unified with the type asked.
///
/// # Mirrors
///
/// `lus_kernel::forms::view_type`, the type of a view (`lang.md` 2.10).
///
/// # Called by
///
/// [`crate::expr::check_against`].
pub fn view<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(pointed) = lus_core::check::tokens::pointee(ctx.cx(), found, 0)? else {
        return Ok(None);
    };
    let Some(wanted) = lus_core::check::tokens::pointee(ctx.cx(), expected, 0)? else {
        return Ok(None);
    };
    // Only where the full type is asked: an unknown pointee takes the
    // some-type as it is.
    if !is_some_type(ctx, &pointed)?
        || is_some_type(ctx, &wanted)?
        || matches!(ctx.force(&wanted)?, Value::Flex(..))
    {
        return Ok(None);
    }
    let fits =
        &mut |ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>| Ok(ctx.unify(origin, ty, expected).is_ok());
    if let Some((viewed, _)) = stated_view(ctx, term, origin, fits)? {
        return Ok(Some(viewed));
    }
    // Where it stands erased, in a type, the address is at the full type the
    // type names: a token says which values the cell has, and the address is
    // one number at each (`lang.md` 2.10).
    if ctx.position() == crate::ctx::Position::Erased {
        match full_values(ctx, &pointed, &wanted, origin)? {
            Fits::Values(values) => {
                let values = ctx.cx_mut().store_mut().add_terms(&values);
                let form = ctx.cx_mut().store_mut().add_form(Form::At(term, values));
                return Ok(Some(ctx.add(Term::Form(form), origin)));
            }
            // A value no conversion fixes is written by no term yet: the
            // address stands as it is, and its type names the values.
            Fits::Open => return Ok(Some(term)),
            Fits::No => {}
        }
    }
    // An empty cell is taken at the full type asked first, and the address
    // is viewed at it then (`lang.md` 2.10).
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(None);
    };
    let address = ctx.eval(term)?;
    for token in crate::tokens::unspent_of(ctx, access)? {
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [cell, at, content, _] = args.as_slice() else {
            continue;
        };
        if !is_uninit(ctx, content)?
            || !is_some_type(ctx, cell)?
            || !crate::call::converts_as_is(ctx, at, &address)?
        {
            continue;
        }
        let Some(params) = full_params(ctx, cell, &wanted, origin)? else {
            continue;
        };
        let loc = ctx.loc(origin);
        let names = ctx.names();
        let (asked, held) = (ctx.show(&wanted, &names), ctx.show(cell, &names));
        let otherwise = Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "type mismatch: `{asked}` is asked of the address of an empty cell of `{held}`, and no statement stands here to take the cell at it"
            ),
        );
        return Err(ElabError::Move(Box::new(crate::moves::Move {
            kind: crate::moves::Kind::Empty {
                token: crate::moves::Token {
                    root: token.root,
                    steps: token.steps.clone(),
                },
                some: *cell,
                params,
            },
            at: origin,
            binder: "the address".to_string(),
            otherwise,
        })));
    }
    // No empty access at the address: where one is inside a token in scope,
    // as the cell of a field in the access to its record, the moves that
    // bring it out are written first, and the view is tried again under
    // them (`lang.md` 4.6).
    let (Some(uninit), Ok(part)) = (
        ctx.cx()
            .signature()
            .builtins()
            .ctor(Known::PreludeContentUninitialized),
        lus_core::check::tokens::whole(ctx.cx()),
    ) else {
        return Ok(None);
    };
    let content =
        lus_core::make::ctor_value(ctx.cx(), uninit, ctx.cx().region().run(vec![pointed]));
    let asked = applied(ctx, access, vec![pointed, address, content, part])?;
    let checkpoint = ctx.checkpoint();
    let request = crate::tokens::request_here(ctx, "the address", &asked, &[], origin)?;
    let held = crate::tokens::unused(ctx)?;
    let loc = ctx.loc(origin);
    let otherwise = Diagnostic::new(codes::TYPE_MISMATCH, loc, "type mismatch".to_string());
    let moved = pieces(ctx, &request, &asked, &held, &otherwise);
    ctx.rewind(checkpoint);
    // Only a move that takes the empty cell out of a token around it: a
    // view brings no content to `.Uninitialized`, so nothing is forgotten or
    // mended for it.
    match moved {
        Err(ElabError::Move(made))
            if matches!(
                made.kind,
                crate::moves::Kind::Cut { .. }
                    | crate::moves::Kind::Open { .. }
                    | crate::moves::Kind::CutRange { .. }
                    | crate::moves::Kind::CutCell { .. }
            ) =>
        {
            Err(ElabError::Move(made))
        }
        Err(ElabError::Move(_)) | Ok(()) => Ok(None),
        Err(other) => Err(other),
    }
}

/// The view of an address of a cell of a some-type at the parameters an
/// access or a shell in scope states (`lang.md` 2.10): `View(address,
/// token)` and its type, the first whose type `fits` takes. The token's
/// content is `.Initialized(value)`; the token is only mentioned, and stays where
/// it is. `None` where no token states the content of the cell.
///
/// # Cost
///
/// A read of the tokens in scope from the innermost, fields of records of
/// tokens among them: for each, one force of its type and, where it is an
/// access or a shell with a content `.Initialized`, one unification of its address
/// with this one under a checkpoint, one typing of the view by
/// `lus_core::check::tokens::form_type`, and `fits`.
///
/// # Mirrors
///
/// `lus_kernel::forms::view_type`, the type of a view.
///
/// # Called by
///
/// [`view`], and the path of a field of a cell of a some-type in
/// [`with_place`].
fn stated_view<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    origin: Origin,
    fits: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, bool>,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(shell), Some(init)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::MemoryShell),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Ok(None);
    };
    let address = ctx.eval(term)?;
    // Every token in scope, a field of a record of tokens among them, as the
    // search of `lang.md` 4.6 reads the scope: the access to the cell, or the
    // shell its cut left, which keeps the erased fields (2.10).
    let tokens = crate::tokens::unused(ctx)?;
    for token in tokens {
        let forced = ctx.force(&token.ty)?;
        let args = match &forced {
            Value::Rigid(Head::Global(id, ..), spine)
            | Value::Unfold(lus_core::value::UnfoldHead::Global(id, ..), spine, _)
                if *id == access || *id == shell =>
            {
                // An access has four arguments, and a shell six.
                match spine.as_slice() {
                    [Elim::App(args)] if args.len() == 4 || args.len() == SHELL_ARITY => *args,
                    _ => continue,
                }
            }
            _ => continue,
        };
        // A token that states the content, or a token at the full type,
        // which an empty cell was taken to: its access, or the shell its cut
        // left.
        let full = matches!(ctx.force(&args[2])?, Value::Ctor(id, ..) if id == init);
        if !full && is_some_type(ctx, &args[0])? {
            continue;
        }
        let checkpoint = ctx.checkpoint();
        if ctx.unify(origin, &args[1], &address).is_err() {
            ctx.rewind(checkpoint);
            continue;
        }
        let (held, _, _) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        let form = ctx.cx_mut().store_mut().add_form(Form::View(term, held));
        let viewed = ctx.add(Term::Form(form), origin);
        let Ok(ty) = form_judged(ctx, Form::View(term, held))? else {
            ctx.rewind(checkpoint);
            continue;
        };
        if !fits(ctx, &ty)? {
            ctx.rewind(checkpoint);
            continue;
        }
        return Ok(Some((viewed, ty)));
    }
    Ok(None)
}

/// The some-type and the values of what it leaves out where one of two
/// cell types is a some-type and the other is its full type at those
/// values (`lang.md` 2.10); `None` otherwise.
pub(crate) fn empty_between<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: &Value<'r>,
    asked: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, Vec<Value<'r>>)>> {
    let (some, full) = match (is_some_type(ctx, held)?, is_some_type(ctx, asked)?) {
        (true, false) => (held, asked),
        (false, true) => (asked, held),
        _ => return Ok(None),
    };
    Ok(full_params(ctx, some, full, origin)?.map(|params| (*some, params)))
}

/// The some-type and the values of what it leaves out where a cell held at
/// the type `held` with the content `content` is taken at the type `asked`
/// (`lang.md` 2.10): an empty cell at any values, a full cell of the full
/// type always, and a full cell of the some-type at the values its content
/// packs. `None` otherwise.
pub(crate) fn taken_between<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: &Value<'r>,
    content: &Value<'r>,
    asked: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, Vec<Value<'r>>)>> {
    let Some((some, params)) = empty_between(ctx, held, asked, origin)? else {
        return Ok(None);
    };
    // The some-type may be the cell of the request, an unknown the
    // statement solved: it is read back here, on terms the move keeps when
    // the statement is undone.
    let some = ctx.force(&some)?;
    let term = ctx.quote(&some)?;
    let some = ctx.eval(term)?;
    if is_uninit(ctx, content)? {
        return Ok(Some((some, params)));
    }
    let Some(packed) = held_value(ctx, content)? else {
        return Ok(None);
    };
    if !is_some_type(ctx, held)? {
        return Ok(Some((some, params)));
    }
    let Value::TupleTy(closure, None) = ctx.force(&some)? else {
        return Ok(None);
    };
    let names: Vec<Name> = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .map(|binders| binders.iter().map(|binder| binder.name).collect())
        .unwrap_or_default();
    for (number, (param, name)) in params.iter().zip(names).enumerate() {
        let field = u32::try_from(number).map_err(|_| ElabError::Core(CoreError::TooDeep))?;
        let packs = lus_core::eval::project(ctx.cx(), packed, field, name)?;
        if !crate::call::converts_as_is(ctx, &packs, param)? {
            return Ok(None);
        }
    }
    Ok(Some((some, params)))
}

/// The values of the parameters a some-type leaves out at which its value
/// has the type `full`, found by unification under fresh unknowns and read
/// back where each is known; `None` where `full` is no type of its value.
/// Nothing the unification solved stays; the terms the values stand on do.
fn full_params<'r>(
    ctx: &mut Ctx<'_, 'r>,
    some: &Value<'r>,
    full: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Vec<Value<'r>>>> {
    let Value::TupleTy(closure, None) = ctx.force(some)? else {
        return Ok(None);
    };
    let Some(binders) = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .map(<[_]>::to_vec)
    else {
        return Ok(None);
    };
    let Some((last, left)) = binders.split_last() else {
        return Ok(None);
    };
    let checkpoint = ctx.checkpoint();
    let mut env = closure.env;
    let mut metas = Vec::with_capacity(left.len());
    for binder in left {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let (_, value) = ctx.fresh_meta(&ty, origin)?;
        env = env.push(ctx.cx().region(), value);
        metas.push(value);
    }
    let value_ty = ctx.eval_in(&env, last.ty)?;
    if ctx.unify(origin, &value_ty, full).is_err() {
        ctx.rewind(checkpoint);
        return Ok(None);
    }
    let mut params = Vec::with_capacity(metas.len());
    for meta in &metas {
        // Read back as the type wrote it, `kit` and not what it unfolds to.
        let term = ctx.quote(meta)?;
        let value = ctx.eval(term)?;
        if !crate::equal_types::is_known(ctx, &value)? {
            ctx.rewind(checkpoint);
            return Ok(None);
        }
        params.push(value);
    }
    // The values read back stand on terms written since the checkpoint: the
    // arguments of a child, a tuple, name its type by a telescope there. The
    // rewind keeps those terms, or the telescope's number would name another
    // one written later.
    ctx.note_kept_terms();
    ctx.rewind(checkpoint);
    Ok(Some(params))
}

/// Whether the value of a some-type has the type `full` at some values of
/// what it leaves out, found by unification under fresh unknowns.
enum Fits {
    /// It has, at these values, as terms.
    Values(Vec<TermId>),
    /// It has, and unification leaves a value open.
    Open,
    /// It has not.
    No,
}

/// The values of what a some-type leaves out at which its value has the
/// type `full` (`lang.md` 2.10). The address at the full type is written
/// with them, so whoever checks it finds none. Nothing unification solved
/// stays but the terms.
fn full_values<'r>(
    ctx: &mut Ctx<'_, 'r>,
    some: &Value<'r>,
    full: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Fits> {
    let Value::TupleTy(closure, None) = ctx.force(some)? else {
        return Ok(Fits::No);
    };
    let Some(binders) = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .map(<[_]>::to_vec)
    else {
        return Ok(Fits::No);
    };
    let Some((last, left)) = binders.split_last() else {
        return Ok(Fits::No);
    };
    let checkpoint = ctx.checkpoint();
    let found: Elab<_> = (|ctx: &mut Ctx<'_, 'r>| {
        let mut env = closure.env;
        let mut unknowns = Vec::with_capacity(left.len());
        for binder in left {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let (_, value) = ctx.fresh_meta(&ty, origin)?;
            env = env.push(ctx.cx().region(), value);
            unknowns.push(value);
        }
        let value_ty = ctx.eval_in(&env, last.ty)?;
        if ctx.unify(origin, &value_ty, full).is_err() {
            return Ok(Fits::No);
        }
        let mut values = Vec::with_capacity(unknowns.len());
        for unknown in &unknowns {
            let term = ctx.quote(unknown)?;
            if lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some() {
                return Ok(Fits::Open);
            }
            values.push(term);
        }
        Ok(Fits::Values(values))
    })(ctx);
    // The terms of the values stay; the solutions are taken back.
    ctx.note_kept_terms();
    ctx.rewind(checkpoint);
    found
}

/// Whether `ty` is an `Access` of a cell of a some-type (`lang.md` 2.10).
pub(crate) fn at_some_type<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(false);
    };
    match arguments_of(ctx, ty, access, 4)? {
        Some(args) => is_some_type(ctx, &args[0]),
        None => Ok(false),
    }
}

/// Whether a type is a some-type: a tuple type whose last field is the
/// value, named by the word of the language, every other field erased
/// (`lang.md` 2.3).
fn is_some_type<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Value::TupleTy(closure, None) = ctx.force(ty)? else {
        return Ok(false);
    };
    let Some(binders) = ctx.cx().store().telescope(closure.telescope) else {
        return Ok(false);
    };
    let Some((last, left)) = binders.split_last() else {
        return Ok(false);
    };
    Ok(ctx.text_of(last.name) == lus_term::term::SOME_VALUE
        && left
            .iter()
            .all(|binder| binder.written == lus_term::term::Written::Ghost))
}
