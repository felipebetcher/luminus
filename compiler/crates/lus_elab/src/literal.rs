//! A decimal literal, which has the type its place asks for (`lang.md`
//! 2.11): a `Nat`, an `Int`, or an integer type whose sign and width are
//! closed. `-` right before the digits is part of the literal.

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, Lvl, Origin, TermId};
use lus_core::integer::{Integer, IntegerType, integer_at, keys_at};
use lus_core::library::Known;
use lus_core::nat::{self, BigUint};
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{BranchData, MatchData, Term};
use lus_core::value::{Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::ExprId;
use lus_syntax::intern::Symbol;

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
pub(crate) fn settle<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    for literal in ctx.take_deferred_literals() {
        let was = ctx.enter_scope(literal.scope.clone());
        let origin = ctx.origin_of_expr(literal.expr);
        let made = typed(
            ctx,
            (literal.expr, literal.digits, literal.negative),
            &literal.expected,
            Waits::No,
        )
        .and_then(|term| ctx.solve_for(origin, &literal.stands_for, term));
        ctx.enter_scope(was);
        made?;
    }
    // A binder an operation on those literals left out may be `Unit` now.
    crate::call::settle_units(ctx)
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
        let made = typed(
            ctx,
            (literal.expr, literal.digits, literal.negative),
            &literal.expected,
            Waits::No,
        )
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
        // A negative literal is an `Int` or a value of a signed type, so
        // one where a `Nat` is expected is a value of another type.
        Value::TypeCon(id, _) if builtins.type_con(Known::PreludeNat) == Some(id) && !negative => {
            Ok(nat_term(ctx, number, origin))
        }
        // Every integer has one spelling: `.NonNeg(n)`, and `.Neg(n - 1)`
        // for `-n`. Minus zero is zero.
        Value::TypeCon(id, _) if builtins.type_con(Known::PreludeInt) == Some(id) => {
            let (Some(non_neg), Some(neg)) = (
                builtins.ctor(Known::PreludeIntCtorNonNeg),
                builtins.ctor(Known::PreludeIntCtorNeg),
            ) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            match nat::pred(&number) {
                Some(before) if negative => Ok(applied(ctx, neg, before, origin)),
                _ => Ok(applied(ctx, non_neg, number, origin)),
            }
        }
        _ => match integer_at(ctx.cx(), &forced, 0)? {
            Integer::Closed(ty) => match ty.bits_of(negative, &number) {
                Some(bits) => Ok(machine(ctx, ty, bits, origin)),
                None => Err(does_not_fit(ctx, expr, ty, negative, &text)),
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

/// An unknown that stands for the literal until the end of its definition,
/// where it is typed by what the rest of the definition fixed.
fn deferred<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (expr, digits, negative): (ExprId, Symbol, bool),
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let (node, value) = ctx.fresh_term_meta(expected, origin)?;
    ctx.defer_literal(DeferredLiteral {
        scope: ctx.scope(),
        expr,
        digits,
        negative,
        expected: *expected,
        stands_for: value,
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
    let Value::TypeCon(type_con, _) = ctx.force(&ty)? else {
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
            made: body,
        } = made;
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        branches.push(BranchData {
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
        scrutinee,
        type_con: Some(type_con),
        motive_name,
        motive,
        branches,
        default: None,
        place: None,
    });
    Ok(ctx.add(Term::Match(id), origin))
}

/// A closed `Nat`, in binary.
fn nat_term<'r>(ctx: &mut Ctx<'_, 'r>, number: BigUint, origin: Origin) -> TermId {
    let nat = ctx.cx_mut().store_mut().add_nat(number);
    ctx.add(Term::Nat(nat), origin)
}

/// A constructor of `Int` on a closed `Nat`.
fn applied<'r>(ctx: &mut Ctx<'_, 'r>, ctor: CtorId, number: BigUint, origin: Origin) -> TermId {
    let field = nat_term(ctx, number, origin);
    let head = ctx.add(Term::Ctor(ctor), origin);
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
