//! A decimal literal, which has the type its place asks for (`lang.md`
//! 2.11): a `Natural`, an `Integer`, or an integer type whose sign and width are
//! closed. `-` right before the digits is part of the literal. One with a
//! point or an exponent is a float literal: a float type, whose precision is
//! closed or a key.

use lus_core::float::{Float, float_at};
use lus_core::integer::{Integer, integer_at, keys_at};
use lus_core::nat::{self, BigUint};
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::ExprId;
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::float::Precision;
use lus_term::ids::{CtorId, Lvl, Origin, TermId};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::term::{BranchData, MatchData, Term};

use crate::ctx::{Ctx, DeferredLiteral};
use crate::error::{Elab, ElabError};
use crate::matching::{CheckerBranch, checker_branch};

/// A number where a type is expected. `negative` is set for `-digits`.
pub(crate) fn check<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    digits: Symbol,
    negative: bool,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    typed(ctx, (expr, digits, negative), expected, Waits::May)
}

/// Whether a literal whose type, or the sign or the width of its integer
/// type, is an unknown may wait for it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Waits {
    /// Where it stands: the rest of the definition may fix the type.
    May,
    /// At the end of the definition, where nothing fixes it any more.
    No,
}

/// The literals whose integer type waited, each typed by what the rest of
/// its definition fixed, or LUS2002 where nothing did (`lang.md` 2.3).
///
/// Where nothing runs, a literal whose type nothing fixed is a number: an
/// `Integer` where it is negative, and a `Natural` otherwise; `m/n` of two
/// digits is then the quotient of `Natural` (`lang.md` 2.11). The negative
/// ones are typed first, so `-1 < 2` meets in `Integer` whichever literal
/// comes first.
pub(crate) fn settle<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let literals = ctx.take_deferred_literals();
    let (negative, others): (Vec<_>, Vec<_>) =
        literals.into_iter().partition(|literal| literal.negative);
    for literal in negative.into_iter().chain(others) {
        let was = ctx.enter_scope(literal.scope.clone());
        let origin = ctx.origin_of_expr(literal.expr);
        let made = number_where_nothing_runs(ctx, &literal, origin)
            .and_then(|()| settled(ctx, &literal))
            .and_then(|term| ctx.solve_for(origin, &literal.stands_for, term));
        ctx.enter_scope(was);
        made?;
    }
    // A binder an operation on those literals left out may be `Unit` now.
    crate::call::settle_units(ctx)
}

/// The literal that waited, typed at what its type is now.
fn settled<'r>(ctx: &mut Ctx<'_, 'r>, literal: &DeferredLiteral<'r>) -> Elab<'r, TermId> {
    // `m/n` of two digits waited as one literal: a `Part` where its type is
    // one, and otherwise the quotient at its type (`lang.md` 2.11).
    if crate::memory::is_fraction(ctx, literal.expr) {
        return crate::expr::check(ctx, literal.expr, &literal.expected);
    }
    typed(
        ctx,
        (literal.expr, literal.digits, literal.negative),
        &literal.expected,
        Waits::No,
    )
}

/// The type of a literal that stood where nothing runs, still an unknown at
/// the end of its definition, made `Natural`, or `Integer` where the literal is
/// negative (`lang.md` 2.11). A literal where the program runs keeps its
/// unknown, which is LUS2002: there the width matters.
fn number_where_nothing_runs<'r>(
    ctx: &mut Ctx<'_, 'r>,
    literal: &DeferredLiteral<'r>,
    origin: Origin,
) -> Elab<'r, ()> {
    if !literal.erased || !matches!(ctx.force(&literal.expected)?, Value::Flex(..)) {
        return Ok(());
    }
    let known = match literal.negative {
        true => Known::PreludeInteger,
        false => Known::PreludeNatural,
    };
    let Some(id) = ctx.cx().signature().builtins().type_con(known) else {
        return Ok(());
    };
    let number = lus_core::make::type_con_value(ctx.cx(), id, lus_core::region::Thin::empty());
    ctx.unify(origin, &number, &literal.expected)
}

/// `m/n` of two digits where its type is still an unknown and nothing runs:
/// an unknown stands for it until the end of its definition, where it is a
/// `Part` if anything tied it to one, as `1/2 + 1/3 < p` does, and otherwise
/// the quotient of `Natural` (`lang.md` 2.11).
///
/// # Cost
///
/// One fresh unknown and one note on the context.
///
/// # Called by
///
/// `crate::operator::binary`.
pub(crate) fn deferred_quotient<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let lus_syntax::ast::Expr::Binary { lhs, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let lus_syntax::ast::Expr::Number(digits) = ctx.expr(lhs) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    deferred(ctx, (expr, digits, false), expected, origin)
}

/// The literals that waited and whose type is fixed now, each typed at it;
/// the others wait on. A goal that reads one of them waits while it stands
/// for the literal, so a step that asks such a goal before the end of the
/// definition, as the length a list owes where an array is asked, types
/// them first (`lang.md` 2.10).
///
/// # Cost
///
/// One force of the type of each literal that waits, and one [`typed`] for
/// each whose type is fixed.
///
/// # Called by
///
/// `crate::expr::array_of_length`.
pub(crate) fn settle_known<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    for literal in ctx.take_deferred_literals() {
        let forced = ctx.force(&literal.expected)?;
        if matches!(forced, Value::Flex(..)) || waits_on_unknown(ctx, &forced)? {
            ctx.defer_literal(literal);
            continue;
        }
        let was = ctx.enter_scope(literal.scope.clone());
        let origin = ctx.origin_of_expr(literal.expr);
        let made = settled(ctx, &literal)
            .and_then(|term| ctx.solve_for(origin, &literal.stands_for, term));
        ctx.enter_scope(was);
        made?;
    }
    Ok(())
}

/// The literal at the type it is expected at.
fn typed<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, digits, negative): (ExprId, Symbol, bool),
    expected: &Value<'r>,
    waits: Waits,
) -> Elab<'r, TermId> {
    let text = ctx.text(digits).to_string();
    if is_float_text(&text) {
        return float(ctx, (expr, digits, negative), expected, waits);
    }
    let Ok(number) = text.parse::<BigUint>() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    let builtins = *ctx.cx().signature().builtins();
    let found = match negative {
        true => "a negative number",
        false => "a number",
    };
    // A type that is an unknown may be fixed later in the definition, by
    // another branch of a `match` or another argument of a call: an
    // unknown stands for the literal until its end (`lang.md` 2.3, 2.6).
    if waits == Waits::May && matches!(forced, Value::Flex(..)) {
        return deferred(ctx, (expr, digits, negative), expected, origin);
    }
    match forced {
        // A negative literal is an `Integer` or a value of a signed type, so
        // one where a `Natural` is expected is a value of another type.
        Value::TypeCon(id, ..)
            if builtins.type_con(Known::PreludeNatural) == Some(id) && !negative =>
        {
            Ok(nat_term(ctx, number, origin))
        }
        // Every integer has one spelling: `.NonNegative(n)`, and `.Negative(n - 1)`
        // for `-n`. Minus zero is zero.
        Value::TypeCon(id, ..) if builtins.type_con(Known::PreludeInteger) == Some(id) => {
            let (Some(non_neg), Some(neg)) = (
                builtins.ctor(Known::PreludeIntegerNonNegative),
                builtins.ctor(Known::PreludeIntegerNegative),
            ) else {
                let lacks = match builtins.ctor(Known::PreludeIntegerNonNegative) {
                    None => Known::PreludeIntegerNonNegative,
                    Some(_) => Known::PreludeIntegerNegative,
                };
                return Err(crate::operator::unknown_builtin(
                    ctx.expr_loc(expr),
                    lacks.name(),
                    lacks.module(),
                    "a literal of `Integer` is one of its two constructors",
                ));
            };
            match nat::pred(&number) {
                Some(before) if negative => Ok(applied(ctx, neg, before, origin)),
                _ => Ok(applied(ctx, non_neg, number, origin)),
            }
        }
        _ => match integer_at(ctx.cx(), &forced, 0)? {
            Integer::Closed(ty) => match ty.bits_of(negative, &number) {
                Some(bits) => Ok(machine(ctx, ty, bits, origin)),
                // Where the hypotheses refute themselves the literal is never
                // reached: the copy of a key whose width the program ruled
                // out, `fits: 300 < power_of_two(bits(width))` at `.Bits8`.
                None => match never_reached(ctx, expected, origin)? {
                    Some(term) => Ok(term),
                    None => Err(does_not_fit(ctx, expr, ty, negative, &text)),
                },
            },
            // A sign or a width that is a key is a constructor in each copy
            // of the body: the literal is one of each case, and fits each.
            Integer::Open => match open_key(ctx, &forced)? {
                Some(level) => by_case(ctx, level, origin, expected, &mut |ctx| {
                    typed(ctx, (expr, digits, negative), expected, waits)
                }),
                // An unknown sign or width may be fixed later in the
                // definition: an unknown stands for the literal until its
                // end (`lang.md` 2.3).
                None if waits == Waits::May && waits_on_unknown(ctx, &forced)? => {
                    deferred(ctx, (expr, digits, negative), expected, origin)
                }
                // The type of the literal is one of the eight, and nothing
                // here says which: the keys are found from another operand,
                // or the call writes them.
                None => Err(ElabError::cannot_infer(
                    ctx.expr_loc(expr),
                    "a literal needs an integer type whose sign and width are known, or are keys",
                )),
            },
            // A float is written with a point: `2.0`, and `2` is no float.
            Integer::Other if float_at(ctx.cx(), &forced, 0)? != Float::Other => {
                let loc = ctx.expr_loc(expr);
                Err(ctx.takes_its_type(
                    loc,
                    "a literal takes its type from where it is used",
                    &format!("an integer literal; a float literal has a point, `{text}.0`"),
                    expected,
                ))
            }
            Integer::Other => {
                let loc = ctx.expr_loc(expr);
                Err(ctx.takes_its_type(
                    loc,
                    "a literal takes its type from where it is used",
                    found,
                    expected,
                ))
            }
        },
    }
}

/// Whether the text of a number is that of a float literal: it has a point
/// or an exponent.
fn is_float_text(text: &str) -> bool {
    text.contains(['.', 'e', 'E'])
}

/// A float literal at the type it is expected at: the bits of the float of
/// the precision nearest the decimal number it writes, a tie to the even
/// one, as `from_bits(p, bits).x`, a value form (`lang.md` 2.11, 2.15). A
/// precision that is a key is one literal for each of its values.
fn float<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, digits, negative): (ExprId, Symbol, bool),
    expected: &Value<'r>,
    waits: Waits,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    if waits == Waits::May && matches!(forced, Value::Flex(..)) {
        return deferred(ctx, (expr, digits, negative), expected, origin);
    }
    let text = ctx.text(digits).to_string();
    match float_at(ctx.cx(), &forced, 0)? {
        Float::Closed(precision) => {
            let written = match negative {
                true => format!("-{text}"),
                false => text.clone(),
            };
            // The parse of Rust rounds a decimal to the nearest float, a tie
            // to the even one, and past the largest finite one to an
            // infinity, as IEEE-754 says of a conversion from decimal.
            let bits = match precision {
                Precision::Single => written.parse::<f32>().map(|x| u64::from(x.to_bits())),
                Precision::Double => written.parse::<f64>().map(f64::to_bits),
            };
            let Ok(bits) = bits else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            float_term(ctx, precision, bits, origin)
        }
        Float::Open => match precision_key(ctx, &forced)? {
            Some(level) => by_case(ctx, level, origin, expected, &mut |ctx| {
                float(ctx, (expr, digits, negative), expected, waits)
            }),
            None if waits == Waits::May => {
                deferred(ctx, (expr, digits, negative), expected, origin)
            }
            None => Err(ElabError::cannot_infer(
                ctx.expr_loc(expr),
                "a float literal needs a float type whose precision is known, or is a key",
            )),
        },
        Float::Other => {
            let loc = ctx.expr_loc(expr);
            Err(ctx.takes_its_type(
                loc,
                "a float literal takes its type from where it is used",
                "a float literal",
                expected,
            ))
        }
    }
}

/// The precision of a float type, where it is a key of the definition.
fn precision_key<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Lvl>> {
    let Value::Rigid(_, spine) = ctx.force(ty)? else {
        return Ok(None);
    };
    let Some(lus_core::value::Elim::App(args)) = spine.first() else {
        return Ok(None);
    };
    let Some(precision) = args.first() else {
        return Ok(None);
    };
    match ctx.force(precision)? {
        Value::Rigid(Head::Var(level), spine)
            if spine.is_empty() && ctx.local_at(level).is_some_and(|local| local.key) =>
        {
            Ok(Some(level))
        }
        _ => Ok(None),
    }
}

/// `from_bits(p, bits).x`, the float literal of these bits.
fn float_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    precision: Precision,
    bits: u64,
    origin: Origin,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let at = Precision::ALL
        .iter()
        .position(|one| *one == precision)
        .unwrap_or(0);
    let (Some(from_bits), Some(ctor)) = (
        builtins.global(Known::FloatsFromBits),
        builtins.ctors(Known::PRECISIONS).get(at).copied().flatten(),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let key = lus_core::make::ctor_value(ctx.cx(), ctor, lus_core::region::Thin::empty());
    let Some(field) = lus_core::eval::from_bits_field(ctx.cx(), &key)? else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let head = ctx.add_mention(lus_core::make::Head::Global(from_bits), origin);
    let precision = ctx.add_mention(lus_core::make::Head::Ctor(ctor), origin);
    let bits = ctx.add(
        Term::Integer(precision_bits(precision_of(at)), bits),
        origin,
    );
    let args = ctx.cx_mut().store_mut().add_terms(&[precision, bits]);
    let call = ctx.add(Term::App(head, args), origin);
    Ok(ctx.add(Term::Proj(call, 0, field), origin))
}

fn precision_of(at: usize) -> Precision {
    Precision::ALL.get(at).copied().unwrap_or(Precision::Double)
}

fn precision_bits(precision: Precision) -> IntegerType {
    precision.bits_type()
}

/// An unknown that stands for the literal until the end of its definition,
/// where it is typed by what the rest of the definition fixed.
fn deferred<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, digits, negative): (ExprId, Symbol, bool),
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let (node, value) = ctx.fresh_put_off_meta(expected, origin)?;
    ctx.defer_literal(DeferredLiteral {
        scope: ctx.scope(),
        expr,
        digits,
        negative,
        expected: *expected,
        stands_for: value,
        erased: ctx.stands_erased(),
    });
    Ok(node)
}

/// Whether the sign or the width of an integer type is an unknown.
fn waits_on_unknown<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Some((sign, width)) = keys_at(ctx.cx(), ty, 0)? else {
        return Ok(false);
    };
    for key in [sign, width] {
        if matches!(ctx.force(&key)?, Value::Flex(..)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The first of the sign and the width of an integer type that is no
/// constructor, where it is a key of the definition. `None` where one is
/// neither, or is not yet known.
fn open_key<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Lvl>> {
    let Some((sign, width)) = keys_at(ctx.cx(), ty, 0)? else {
        return Ok(None);
    };
    for key in [sign, width] {
        match ctx.force(&key)? {
            Value::Ctor(..) => {}
            Value::Rigid(Head::Var(level), spine)
                if spine.is_empty() && ctx.local_at(level).is_some_and(|local| local.key) =>
            {
                return Ok(Some(level));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// A `match` on the key at `level`, with what `inside` makes in each case
/// at the type `expected`. A key is closed in each copy, so the `match` is
/// decided there and compiles to the branch taken (`lang.md` 2.15).
fn by_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    level: Lvl,
    origin: Origin,
    expected: &Value<'r>,
    inside: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let depth = ctx.depth();
    let ix = level
        .to_index(depth)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let scrutinee = ctx.add(Term::Var(ix), origin);
    let ty = ctx
        .local_at(level)
        .map(|local| local.ty)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let Value::TypeCon(type_con, ..) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let ctors = ctx
        .cx()
        .signature()
        .type_con(type_con)
        .map(|decl| decl.ctors.to_vec())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let mut branches = Vec::with_capacity(ctors.len());
    for ctor in ctors {
        let Some(made) = checker_branch(ctx, level, ctor, origin, inside)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let CheckerBranch {
            names,
            hypotheses,
            trace,
            made: body,
        } = made;
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        let trace = ctx.cx_mut().store_mut().add_steps(&trace);
        branches.push(BranchData {
            trace,
            ctor: Some(ctor),
            names,
            hypotheses,
            body,
        });
    }
    // The motive stands under the scrutinee and says nothing of it: the
    // branch defines the key, which is a local.
    let under = Lvl(depth.0.saturating_add(1));
    let motive = quote(ctx.cx_mut(), under, expected, QuoteMode::Folded)?;
    let branches = ctx.cx_mut().store_mut().add_branches(&branches);
    let motive_name = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_match(MatchData {
        omitted: lus_term::term::Range::empty(),
        scrutinee,
        type_con: Some(type_con),
        motive_name,
        motive,
        branches,
        default: None,
        place: None,
        of: None,
        respects: None,
    });
    Ok(ctx.add(Term::Match(id), origin))
}

/// The `match` with no branch on a proof of `Empty` from the hypotheses in
/// scope, at the type `expected`: what stands for a literal that does not
/// fit its type where no value reaches (`lang.md` 2.11). `None` where the
/// hypotheses do not refute themselves.
///
/// # Cost
///
/// One [`Ctx::ask_quietly`] of `Empty`, which a literal that fits never
/// pays.
///
/// # Called by
///
/// `typed`.
fn never_reached<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(empty) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEmpty)
    else {
        return Ok(None);
    };
    let none = ctx.cx().region().run(Vec::new());
    let goal = lus_core::make::type_con_value(ctx.cx(), empty, none);
    let crate::holes::Asked::Proved(proof) = ctx.ask_quietly(&goal, origin)? else {
        return Ok(None);
    };
    // The proof is bound as a ghost and the `match` is on that binding, as
    // `none: Empty = _; match none { }` writes it.
    let under = Lvl(ctx.depth().0.saturating_add(1));
    let scrutinee = ctx.add(Term::Var(lus_term::ids::Ix(0)), origin);
    let body = crate::holes::no_branch(ctx.cx_mut(), under, scrutinee, expected)?;
    let ty = ctx.quote(&goal)?;
    let name = ctx.no_name();
    Ok(Some(crate::memory::binding(
        ctx,
        name,
        ty,
        lus_term::term::Written::Ghost,
        proof,
        body,
        origin,
    )))
}

/// A closed `Natural`, in binary.
fn nat_term<'r>(ctx: &mut Ctx<'_, 'r>, number: BigUint, origin: Origin) -> TermId {
    let nat = ctx.cx_mut().store_mut().add_nat(number);
    ctx.add(Term::Nat(nat), origin)
}

/// A constructor of `Integer` on a closed `Natural`.
fn applied<'r>(ctx: &mut Ctx<'_, 'r>, ctor: CtorId, number: BigUint, origin: Origin) -> TermId {
    let field = nat_term(ctx, number, origin);
    let head = lus_core::make::add_ctor(ctx.cx_mut(), ctor, origin);
    let args = ctx.cx_mut().store_mut().add_terms(&[field]);
    ctx.add(Term::App(head, args), origin)
}

/// A literal of an integer type, from its bits: it carries its type.
fn machine<'r>(ctx: &mut Ctx<'_, 'r>, ty: IntegerType, bits: u64, origin: Origin) -> TermId {
    ctx.add(Term::Integer(ty, bits), origin)
}

/// LUS2015: the literal, the type, and the range the type holds.
fn does_not_fit<'r>(
    ctx: &Ctx<'_, 'r>,
    expr: ExprId,
    ty: IntegerType,
    negative: bool,
    digits: &str,
) -> ElabError<'r> {
    let literal = match negative {
        true => format!("-{digits}"),
        false => digits.to_string(),
    };
    let lowest = ty.lowest_text();
    let highest = ty.highest().to_string();
    let name = ty.name();
    ElabError::of(
        Diagnostic::new(
            codes::U64_LITERAL_DOES_NOT_FIT,
            ctx.expr_loc(expr),
            format!("`{literal}` does not fit `{name}`, which holds `{lowest}` to `{highest}`"),
        )
        .with_data("literal", Data::str(&literal))
        .with_data("type", Data::str(name))
        .with_data("lowest", Data::str(&lowest))
        .with_data("highest", Data::str(&highest)),
    )
}
