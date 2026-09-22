//! The measure of a `decreases` (`lang.md` 2.8).
//!
//! One measure is a `Nat` and its fuel is `Acc(Nat, Lt, m)`; a tuple of
//! measures nests under `Lex`, as `wf_lex` of the prelude builds it. This file
//! makes the type of the fuel and the first fuel from the shape of the tuple.
//! Only `loops.rs` and the search for a measure of `decreases _` call it.
//!
//! The type of the measure, the order it goes down in and the function that
//! gives an `Acc` of every value are closed terms: they speak of `Nat`, `Lt`,
//! `Lex`, `wf_nat` and `wf_lex` and of nothing the source binds. Only the
//! measure itself mentions the state, so only it is read again at the first
//! values.

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, Ix, Mark, Origin, TermId, TypeConId};
use lus_core::term::{Binder, Term};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::expr::{check, global_type};

/// How deep a tuple of measures may nest. The parser stops far below this, so
/// no source reaches it.
const MAX_NESTING: u32 = 64;

/// The shape of a measure as the source wrote it: one `Nat`, or a pair whose
/// first part counts more (`lang.md` 2.8).
pub enum Shape {
    /// One measure, which is a `Nat`.
    One(ExprId),
    /// `(a, b)`: two measures, the first counting more. More measures nest,
    /// as `(a, (b, c))`.
    Pair(Box<Shape>, Box<Shape>),
}

/// The fuel a measure asks for: the type the measure lives in, the order it
/// goes down in, the measure itself, the function that gives an `Acc` of every
/// value, and the type of the fuel binder.
pub struct Built {
    /// The type of the measure: `Nat`, or a tuple of two measures.
    pub ty: TermId,
    /// The order the measure goes down in: `Lt`, or the `Lex` of a pair.
    pub less: TermId,
    /// The measure, under the binders it is written with.
    pub value: TermId,
    /// Every value of the type is accessible: `wf_nat`, or a `wf_lex` of the
    /// two parts.
    pub all: TermId,
    /// The type of the fuel: `Acc(ty, less, value)`.
    pub fuel: TermId,
    /// The two parts of a pair, which the first fuel of a pair needs.
    parts: Option<(Box<Built>, Box<Built>)>,
}

/// The shape of the measure the source wrote: a tuple is a pair of measures,
/// and anything else is one measure.
pub fn shape_of(ctx: &Ctx, measure: ExprId) -> Elab<Shape> {
    shape_at(ctx, measure, 0)
}

fn shape_at(ctx: &Ctx, measure: ExprId, depth: u32) -> Elab<Shape> {
    if depth >= MAX_NESTING {
        return Err(ElabError::at(
            codes::TERM_TOO_DEEP,
            ctx.expr_loc(measure),
            "this measure nests deeper than the checker goes",
        ));
    }
    let Expr::Tuple { elems } = ctx.expr(measure) else {
        return Ok(Shape::One(measure));
    };
    let elems = ctx.args(elems);
    for elem in &elems {
        // A measure is no call, so a name in front of a colon names nothing
        // (`lang.md` 2.8).
        if let Some(name) = elem.name {
            let text = ctx.text(name.sym);
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::NO_IMPLICIT_PARAMETER,
                    ctx.loc_of_span(name.span),
                    format!("`{text}` is no implicit parameter of a measure"),
                )
                .with_data("name", Data::str(text)),
            ));
        }
    }
    let [first, second] = elems.as_slice() else {
        // `lang.md` 2.8 gives two measures in a pair and nests for more:
        // `(a, (b, c))`.
        let found = elems.len();
        return Err(ElabError::of(
            Diagnostic::new(
                codes::WRONG_NUMBER_OF_ARGUMENTS,
                ctx.expr_loc(measure),
                format!("a tuple of measures takes 2 measures and got {found}"),
            )
            .with_data(
                "parameters",
                Data::List(vec![Data::str("a"), Data::str("b")]),
            )
            .with_data("found", Data::str(found.to_string()))
            .with_note(
                ctx.expr_loc(measure),
                "more measures nest, as `decreases (a, (b, c))`",
            ),
        ));
    };
    let next = depth.saturating_add(1);
    let first = shape_at(ctx, first.value, next)?;
    let second = shape_at(ctx, second.value, next)?;
    Ok(Shape::Pair(Box::new(first), Box::new(second)))
}

/// Elaborates a measure and builds the type of the fuel it asks for. Each
/// leaf is checked against `Nat`; the caller stands in an erased position, as
/// a measure is erased (`lang.md` 2.14).
pub fn elaborate(ctx: &mut Ctx, shape: &Shape, origin: Origin) -> Elab<Built> {
    match shape {
        Shape::One(measure) => {
            let loc = ctx.expr_loc(*measure);
            let nat = nat_type(ctx, loc)?;
            let value = check(ctx, *measure, &Value::TypeCon(nat, [].into()))?;
            one(ctx, value, loc, origin)
        }
        Shape::Pair(first, second) => {
            let first = elaborate(ctx, first, origin)?;
            let second = elaborate(ctx, second, origin)?;
            pair(ctx, first, second, origin)
        }
    }
}

/// The fuel of one `Nat` measure that is already a term where the caller
/// stands: `Acc(Nat, Lt, value)` under `wf_nat`. It is what a measure the
/// checker is asked for gets, whose value is an unknown until one of the
/// candidates of `lang.md` 2.14 is taken.
pub fn one(ctx: &mut Ctx, value: TermId, loc: Loc, origin: Origin) -> Elab<Built> {
    let nat = nat_type(ctx, loc)?;
    let ty = ctx.add(Term::TypeCon(nat), origin);
    let less = ctx.add(Term::Global(lt(ctx, loc)?), origin);
    let all = ctx.add(Term::Global(wf_nat(ctx, loc)?), origin);
    let fuel = accessible(ctx, ty, less, value, loc, origin)?;
    Ok(Built {
        ty,
        less,
        value,
        all,
        fuel,
        parts: None,
    })
}

/// `Nat` of the prelude as a value, the type every measure the checker tries
/// has (`lang.md` 2.14).
pub fn nat_value(ctx: &Ctx, loc: Loc) -> Elab<Value> {
    Ok(Value::TypeCon(nat_type(ctx, loc)?, [].into()))
}

/// The fuel a call of the loop starts from, and its type: `wf_nat(m)` for one
/// measure and `wf_lex(...)` for a pair, with the measure read at the first
/// values.
pub fn first_fuel(
    ctx: &mut Ctx,
    built: &Built,
    at_firsts: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<(TermId, Value)> {
    // The core writes every argument, the implicit ones too
    // (`lang.md` 2.3): the measure of `wf_nat` and the pair of `wf_lex` are
    // implicit, and they come last.
    let (global, args) = match &built.parts {
        None => (wf_nat(ctx, loc)?, vec![at_firsts]),
        Some((first, second)) => (
            wf_lex(ctx, loc)?,
            vec![
                first.ty,
                second.ty,
                first.less,
                second.less,
                first.all,
                second.all,
                at_firsts,
            ],
        ),
    };
    let head = ctx.add(Term::Global(global), origin);
    let term = applied(ctx, head, &args, origin);
    let ty = result_of(ctx, global, &args)?;
    Ok((term, ty))
}

/// The type of a call of a global at its arguments, where the caller stands.
fn result_of(ctx: &mut Ctx, global: GlobalId, args: &[TermId]) -> Elab<Value> {
    let declared = global_type(ctx, global)?;
    let Value::Pi(closure) = ctx.force(&declared)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(ctx.eval(*arg)?);
    }
    ctx.close(&closure, &values)
}

/// A pair of measures: the type is a tuple of the two, the order is `Lex` of
/// them, and `wf_lex` gives an `Acc` of every pair, exactly as `lex_acc`
/// writes its result type in the prelude.
fn pair(ctx: &mut Ctx, first: Built, second: Built, origin: Origin) -> Elab<Built> {
    let loc = ctx.definition_loc();
    let ty = tuple_type(ctx, first.ty, second.ty, origin);
    let less = lex_order(ctx, &first, &second, ty, origin, loc)?;
    let all = every_pair(ctx, &first, &second, ty, origin, loc)?;
    let fields = ctx
        .cx_mut()
        .store_mut()
        .add_terms(&[first.value, second.value]);
    let value = ctx.add(Term::Tuple(ty, fields), origin);
    let fuel = accessible(ctx, ty, less, value, loc, origin)?;
    Ok(Built {
        ty,
        less,
        value,
        all,
        fuel,
        parts: Some((Box::new(first), Box::new(second))),
    })
}

/// `tuple (* first: A, * second: B)`, the type of a pair of measures. Both
/// parts are `*`, as the prelude writes them: a measure is read, not moved.
fn tuple_type(ctx: &mut Ctx, first: TermId, second: TermId, origin: Origin) -> TermId {
    let binders = [
        Binder {
            mark: Mark::Many,
            name: ctx.made_name("first"),
            implicit: false,
            ty: first,
        },
        Binder {
            mark: Mark::Many,
            name: ctx.made_name("second"),
            implicit: false,
            ty: second,
        },
    ];
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    ctx.add(Term::TupleTy(telescope, None), origin)
}

/// `function (small, big) { Lex(A, B, less_a, less_b, small, big); }`: a pair
/// goes down when its first part does, or when the first part stays and the
/// second goes down.
fn lex_order(
    ctx: &mut Ctx,
    first: &Built,
    second: &Built,
    ty: TermId,
    origin: Origin,
    loc: Loc,
) -> Elab<TermId> {
    let lex = lex(ctx, loc)?;
    let head = ctx.add(Term::TypeCon(lex), origin);
    // The body stands under the two binders, so `small` is index one and
    // `big` index zero.
    let small = ctx.add(Term::Var(Ix(1)), origin);
    let big = ctx.add(Term::Var(Ix(0)), origin);
    let body = applied(
        ctx,
        head,
        &[first.ty, second.ty, first.less, second.less, small, big],
        origin,
    );
    let binders = [
        // The order of a type is a type former, and a type former has no
        // implicit parameters (`lang.md` 2.3).
        Binder {
            mark: Mark::Erased,
            name: ctx.made_name("small"),
            implicit: false,
            ty,
        },
        Binder {
            mark: Mark::Erased,
            name: ctx.made_name("big"),
            implicit: false,
            ty,
        },
    ];
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::Lam(telescope, body), origin))
}

/// `function (pair) { wf_lex(A, B, less_a, less_b, all_a, all_b, pair); }`:
/// every pair is accessible when both parts are. It is what a deeper nesting
/// passes as the `all` of its second part.
fn every_pair(
    ctx: &mut Ctx,
    first: &Built,
    second: &Built,
    ty: TermId,
    origin: Origin,
    loc: Loc,
) -> Elab<TermId> {
    let head = ctx.add(Term::Global(wf_lex(ctx, loc)?), origin);
    let pair = ctx.add(Term::Var(Ix(0)), origin);
    let body = applied(
        ctx,
        head,
        &[
            first.ty,
            second.ty,
            first.less,
            second.less,
            first.all,
            second.all,
            pair,
        ],
        origin,
    );
    let binders = [Binder {
        mark: Mark::Erased,
        name: ctx.made_name("pair"),
        // The pair is the one the result speaks of, so it is implicit, as
        // `all_b` of `wf_lex` declares it (`lang.md` 2.3).
        implicit: true,
        ty,
    }];
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::Lam(telescope, body), origin))
}

/// `Acc(T, less, x)`: the type of the fuel of a measure (`lang.md` 2.8).
fn accessible(
    ctx: &mut Ctx,
    ty: TermId,
    less: TermId,
    value: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<TermId> {
    let acc = acc_type(ctx, loc)?;
    let head = ctx.add(Term::TypeCon(acc), origin);
    Ok(applied(ctx, head, &[ty, less, value], origin))
}

/// A head applied to its arguments. A call of the core carries every
/// argument, the implicit ones too (`lang.md` 2.3).
fn applied(ctx: &mut Ctx, head: TermId, args: &[TermId], origin: Origin) -> TermId {
    if args.is_empty() {
        return head;
    }
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

// ---- the names a `decreases` needs -----------------------------------------

/// `Nat` of the prelude, the type of one measure.
fn nat_type(ctx: &Ctx, loc: Loc) -> Elab<TypeConId> {
    ctx.cx()
        .signature()
        .builtins()
        .nat
        .ok_or_else(|| missing(loc, "Nat"))
}

/// `Acc` of the prelude, the type of the fuel.
pub fn acc_type(ctx: &Ctx, loc: Loc) -> Elab<TypeConId> {
    ctx.cx()
        .signature()
        .builtins()
        .acc_type
        .ok_or_else(|| missing(loc, "Acc"))
}

/// The `acc` constructor, which the body of a loop takes apart to reach
/// `below`.
pub fn acc_ctor(ctx: &Ctx, loc: Loc) -> Elab<CtorId> {
    ctx.cx()
        .signature()
        .builtins()
        .acc
        .ok_or_else(|| missing(loc, "acc"))
}

/// `Lt` of the prelude, the order one measure goes down in.
fn lt(ctx: &Ctx, loc: Loc) -> Elab<GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .lt
        .ok_or_else(|| missing(loc, "Lt"))
}

/// `Lex` of the prelude, the order a pair of measures goes down in.
fn lex(ctx: &Ctx, loc: Loc) -> Elab<TypeConId> {
    ctx.cx()
        .signature()
        .builtins()
        .lex
        .ok_or_else(|| missing(loc, "Lex"))
}

/// `wf_nat` of the prelude: every `Nat` is accessible.
fn wf_nat(ctx: &Ctx, loc: Loc) -> Elab<GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .wf_nat
        .ok_or_else(|| missing(loc, "wf_nat"))
}

/// `wf_lex` of the prelude: every pair is accessible when both parts are.
fn wf_lex(ctx: &Ctx, loc: Loc) -> Elab<GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .wf_lex
        .ok_or_else(|| missing(loc, "wf_lex"))
}

/// LUS1004: a name a `decreases` stands for that the prelude of the run does
/// not define.
fn missing(loc: Loc, name: &str) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::UNKNOWN_NAME,
            loc,
            format!("`{name}` is not a name in scope"),
        )
        .with_data("name", Data::str(name))
        .with_note(loc, format!("a `decreases` needs `{name}` of the prelude")),
    )
}
