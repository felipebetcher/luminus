//! A decimal literal, which has the type its place asks for (`lang.md`
//! 2.11): a `Nat`, an `Int`, or an integer type whose sign and width are
//! closed. `-` right before the digits is part of the literal.

use lus_core::ids::{CtorId, Origin, TermId};
use lus_core::integer::{Integer, IntegerType, integer_at};
use lus_core::nat::{self, BigUint};
use lus_core::term::Term;
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::ExprId;
use lus_syntax::intern::Symbol;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// A number where a type is expected. `negative` is set for `-digits`.
pub(crate) fn check(
    ctx: &mut Ctx,
    expr: ExprId,
    digits: Symbol,
    negative: bool,
    expected: &Value,
) -> Elab<TermId> {
    let text = ctx.text(digits).to_string();
    let Ok(number) = text.parse::<BigUint>() else {
        return Err(ElabError::Core(lus_core::error::CoreError::Malformed));
    };
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    let builtins = *ctx.cx().signature().builtins();
    let found = match negative {
        true => "a negative number",
        false => "a number",
    };
    match forced {
        // A negative literal is an `Int` or a value of a signed type, so
        // one where a `Nat` is expected is a value of another type.
        Value::TypeCon(id, _) if builtins.nat == Some(id) && !negative => {
            Ok(nat_term(ctx, number, origin))
        }
        // Every integer has one spelling: `.NonNeg(n)`, and `.Neg(n - 1)`
        // for `-n`. Minus zero is zero.
        Value::TypeCon(id, _) if builtins.int == Some(id) => {
            let (Some(non_neg), Some(neg)) = (builtins.non_neg, builtins.neg) else {
                return Err(ElabError::Core(lus_core::error::CoreError::BadId));
            };
            match nat::pred(&number) {
                Some(before) if negative => Ok(applied(ctx, neg, before, origin)),
                _ => Ok(applied(ctx, non_neg, number, origin)),
            }
        }
        _ => match integer_at(ctx.cx(), &forced, 0)? {
            Integer::Closed(ty) => match ty.bits_of(negative, &number) {
                Some(bits) => machine(ctx, expr, ty, bits, origin),
                None => Err(does_not_fit(ctx, expr, ty, negative, &text)),
            },
            // The type of the literal is one of the eight, and nothing here
            // says which: the keys are found from another operand, or the
            // call writes them.
            Integer::Open => Err(ElabError::cannot_infer(
                ctx.expr_loc(expr),
                "a literal needs an integer type whose sign and width are known",
            )),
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

/// A closed `Nat`, in binary.
fn nat_term(ctx: &mut Ctx, number: BigUint, origin: Origin) -> TermId {
    let nat = ctx.cx_mut().store_mut().add_nat(number);
    ctx.add(Term::Nat(nat), origin)
}

/// A constructor of `Int` on a closed `Nat`.
fn applied(ctx: &mut Ctx, ctor: CtorId, number: BigUint, origin: Origin) -> TermId {
    let field = nat_term(ctx, number, origin);
    let head = ctx.add(Term::Ctor(ctor), origin);
    let args = ctx.cx_mut().store_mut().add_terms(&[field]);
    ctx.add(Term::App(head, args), origin)
}

/// A literal of an integer type, from its bits.
fn machine(
    ctx: &mut Ctx,
    expr: ExprId,
    ty: IntegerType,
    bits: u64,
    origin: Origin,
) -> Elab<TermId> {
    if ty == IntegerType::U64 {
        return Ok(ctx.add(Term::U64(bits), origin));
    }
    // The core has one literal of a machine integer, and its type is
    // `u64`: a literal of another integer type has no term yet.
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        &format!("a literal of `{}`", ty.name()),
    ))
}

/// LUS2015: the literal, the type, and the range the type holds.
fn does_not_fit(
    ctx: &Ctx,
    expr: ExprId,
    ty: IntegerType,
    negative: bool,
    digits: &str,
) -> ElabError {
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
