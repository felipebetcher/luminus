//! A vector literal (`lang.md` 2.10): a list literal where a
//! `Vector(sign, width, lanes)` is expected, one item per lane.
//!
//! It is the calls a program would write: `splat` of item 0, then `insert`
//! of item `i` at lane `i` for each item after it, each `inside` a decided
//! hole. So `lane` of it computes in the checker by the statements of those
//! two calls. A literal of integer literals is a value form, the chain of
//! those calls read as it is written (`lang.md` 2.15).

use lus_core::ids::TermId;
use lus_core::integer::{IntegerType, Sign, Width};
use lus_core::library::Known;
use lus_core::simd::{Vector, vector_at};
use lus_core::term::{Term, Written};
use lus_core::value::{Elim, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::ExprId;

use crate::call::{self, Entry};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::expr::Literal;
use crate::path::{self, Field};

/// The vector a literal builds where `forced`, the expected type forced, is
/// a `Vector`, and `None` where it is no vector.
pub(crate) fn check_literal<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    literal: Literal,
    forced: &Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    let builtins = *ctx.cx().signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = forced else {
        return Ok(None);
    };
    if builtins.global(Known::SimdVector) != Some(*id) {
        return Ok(None);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(None);
    };
    let [sign, width, lanes] = &keys[..] else {
        return Ok(None);
    };
    let loc = ctx.expr_loc(expr);
    let origin = ctx.origin_of_expr(expr);
    let (Some(splat), Some(insert)) = (
        builtins.global(Known::SimdSplat),
        builtins.global(Known::SimdInsert),
    ) else {
        return Err(crate::operator::unknown_builtin(
            loc,
            "splat",
            "simd",
            "a vector literal is `splat` then `insert` of `simd.lus`",
        ));
    };
    // The keys of both calls are those of the type, as values the call
    // takes as they are written: each is a constructor (`lang.md` 2.15).
    let closed = matches!(ctx.force(sign)?, Value::Ctor(_, ref args, ..) if args.is_empty());
    let count = match vector_at(ctx.cx(), forced, 0)? {
        Vector::Closed(shape) if closed => shape.lanes.count(),
        _ => {
            let shown = shown(ctx, expected);
            return Err(mismatch(
                loc,
                format!(
                    "the sign, the width and the count of lanes of `{shown}` are not known here, \
                     and a vector literal builds a vector of known lanes"
                ),
            ));
        }
    };
    let Literal::Items(range) = literal else {
        let shown = shown(ctx, expected);
        return Err(mismatch(
            loc,
            format!(
                "`[e; n]` builds no vector: `splat(x = e)` gives a `{shown}` whose every lane is `e`"
            ),
        ));
    };
    let items = ctx
        .ast()
        .map(|ast| ast.expr_list(range).to_vec())
        .unwrap_or_default();
    if u32::try_from(items.len()).ok() != Some(count) {
        let written = items.len();
        let shown = shown(ctx, expected);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                loc,
                format!(
                    "a `{shown}` has {count} lanes, and this vector literal has {written} items: \
                     write one item per lane"
                ),
            )
            .with_data("lanes", Data::str(count.to_string()))
            .with_data("items", Data::str(written.to_string())),
        ));
    }
    let sign_term = ctx.quote(sign)?;
    let width_term = ctx.quote(width)?;
    let lanes_term = ctx.quote(lanes)?;
    let usize_type = IntegerType {
        sign: Sign::Unsigned,
        width: Width::W64,
    };
    let usize_value = lus_core::integer::integer_type_value(ctx.cx(), usize_type, 0)?;
    // The types of the three keys, each a type of the library with no
    // parameter.
    let key_type = |known: Known| -> Elab<'r, Value<'r>> {
        builtins
            .type_con(known)
            .map(|id| lus_core::make::type_con_value(ctx.cx(), id, lus_core::region::Thin::empty()))
            .ok_or_else(|| ElabError::never_reached(loc, "a key of `Vector` has no type"))
    };
    let keys = [
        ("sign", sign_term, key_type(Known::FixedIntegersSign)?),
        ("width", width_term, key_type(Known::FixedIntegersWidth)?),
        ("lanes", lanes_term, key_type(Known::SimdLanes)?),
    ];
    let mut vector: Option<TermId> = None;
    for (at, item) in items.into_iter().enumerate() {
        let mut entries: Vec<(&str, Entry)> = keys
            .iter()
            .map(|(name, term, ty)| (*name, Entry::Term(*term, *ty)))
            .collect();
        entries.push(("x", Entry::Expr(item)));
        let (global, name, field) = match vector {
            None => (splat, "splat", "v"),
            Some(before) => {
                let lane = u64::try_from(at).unwrap_or(u64::MAX);
                let index = ctx.add(Term::Integer(usize_type, lane), origin);
                entries.push(("v", Entry::Term(before, *forced)));
                entries.push(("i", Entry::Term(index, usize_value)));
                (insert, "insert", "result")
            }
        };
        let called = call::apply_named(ctx, global, &entries, origin, name)?;
        let field = Field {
            number: 0,
            name: ctx.made_name(field),
            ty: *forced,
            written: Written::None,
        };
        // Up to an item that is no integer literal, the literal is a value
        // form, the field of the call read as it is written (`lang.md`
        // 2.15). From there each call is bound with no name and its first
        // field read, as a path on a call that a program writes is (2.10).
        let read = ctx.add(Term::Proj(called.term, field.number, field.name), origin);
        vector = Some(if lus_core::simd::is_literal_term(ctx.cx(), read) {
            read
        } else {
            path::projection(ctx, origin, called.term, &called.result, &field)?
        });
    }
    let Some(vector) = vector else {
        return Err(ElabError::never_reached(loc, "a vector of no lanes"));
    };
    crate::expr::check_against(ctx, vector, forced, expected, origin).map(Some)
}

/// The expected type as an error writes it.
fn shown<'r>(ctx: &mut Ctx<'_, 'r>, expected: &Value<'r>) -> String {
    let names = ctx.names();
    ctx.show(expected, &names)
}

/// LUS2001 for a vector literal that does not fit its type (`lang.md`
/// 2.10).
fn mismatch<'r>(loc: lus_diag::span::Loc, message: String) -> ElabError<'r> {
    ElabError::of(Diagnostic::new(codes::TYPE_MISMATCH, loc, message))
}
