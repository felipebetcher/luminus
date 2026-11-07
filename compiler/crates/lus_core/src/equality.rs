//! The equality of `lang.md` 1.5: `Equal(a, b)` is a claim computed from the
//! type of its two sides once the head of that type is known.
//!
//! `Equal` stays the former of the prelude, applied to the type and the two
//! sides, and `.Reflexivity` its constructor. What it computes to is asked where
//! it is needed, and never by evaluation: conversion asks it where an `Equal`
//! meets another form or another `Equal` it is not found equal to, and the
//! elaborator where a function, a tuple, a call or a field meets an `Equal`.
//! So a hypothesis `Equal(e, .C(fields))` stays an `Equal` wherever it is read.
//!
//! The rows, in the order they are tried, with `T` forced:
//!
//! - a claim: `Unit`;
//! - a function type `function (x: A) -> B`: `0 function (x: A) -> Equal(a(x),
//!   b(x))`, over the binders of `T` as they are written;
//! - `proposition Type`, or any sort where both sides are claims: `(to: function
//!   (p: a) -> b, back: function (q: b) -> a)`;
//! - a tuple type: the tuple of the equalities of its fields, each field of
//!   a side its component where the side is written as a tuple and its
//!   projection otherwise;
//! - a `type`, both sides written with a constructor, a closed `Natural` as
//!   `.Zero` or `.Successor`: `Empty` for two constructors, and for one the tuple
//!   of the equalities of its fields; two closed numbers at once, `Unit`
//!   where they are one and `Empty` where not;
//! - `Type`, two sides of two different formers neither of which is a
//!   claim: `Empty`;
//! - two literals of an integer type that differ: `Empty`.
//! - two values of an integer type: the equality of their numbers,
//!   `Equal(Natural, natural(a), natural(b))` where the type is unsigned and of `integer`
//!   where it is signed or its sign is not known.
//!
//! A field whose type mentions earlier fields is compared as a dependent
//! pair is: the field of the left side cast to the type at the fields of
//! the right side, along `ap` of that type over the tuple of the earlier
//! fields, whose equality the earlier fields of the row prove. Anything else
//! does not compute, and is compared by its arguments.

use crate::class::{Locals, is_claim};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, cast_of, eval_at, force_at, project};
use crate::ids::{GlobalId, Ix, Lvl, Name, Origin, TermId, TypeConId};
use crate::library::Known;
use crate::nat;
use crate::quote::{QuoteMode, quote};
use crate::signature::GlobalKind;
use crate::term::{Binder, PiClass, SortClass, Term, Written};
use crate::value::{Env, Head, Value};

/// The names the row of `proposition Type` gives its binders: `to`, `back`, and
/// the two parameters. Conversion reads no name, so it passes any; the
/// elaborator passes the words, since a tuple written against the row
/// names its fields.
pub type EqNames = [Name; 4];

/// What `Equal(ty, left, right)` computes to at `depth`, or `None` where no
/// row of the table applies.
///
/// # Cost
///
/// Forces the type, and where a row applies quotes the sides it names at
/// the depth it writes them, builds the term of the row and evaluates it:
/// linear in the size of the two sides. A tuple type or a constructor reads
/// the type of each of its fields once more to see that it mentions no
/// earlier field.
///
/// # Mirrors
///
/// `lus_kernel` computes the same rows from `lang.md` 1.5.
///
/// # Called by
///
/// `crate::conv::Conversion::equalities`, `lus_elab::ctx::Ctx::unfold_equality`.
pub fn unfold_eq<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    names: EqNames,
    closer: Option<&mut dyn FamilyCloser<'r>>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let mut none = NoClosing;
    let closer: &mut dyn FamilyCloser<'r> = match closer {
        Some(closer) => closer,
        None => &mut none,
    };
    let builtins = *cx.signature().builtins();
    let (Some(eq), Some(unit), Some(empty)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeUnit),
        builtins.type_con(Known::PreludeEmpty),
    ) else {
        return Ok(None);
    };
    let ty = force_at(cx, *ty, rec)?;
    // A claim is read with the types of the variables of the scope, where
    // the caller gave them.
    let claim = |cx: &Cx<'r>, value: &Value<'r>| -> Result<bool, CoreError> {
        let lookup = |level: Lvl| cx.local_type(level);
        is_claim(cx, Locals::Lookup(depth, &lookup), value)
    };
    if claim(cx, &ty)? {
        return Ok(Some(Value::TypeCon(unit, cx.region().run(Vec::new()))));
    }
    let built = match ty {
        Value::Pi(..) => pointwise(cx, depth, eq, (&ty, left, right))?,
        Value::Sort(_, SortClass::Prop) => both_ways(cx, depth, (left, right), names)?,
        // Sorts are compared by level alone, so two claims at any sort are
        // equal when each implies the other, and a claim is no other former
        // than a type is (`lang.md` 1.4).
        Value::Sort(..) if claim(cx, left)? || claim(cx, right)? => {
            let both = claim(cx, left)? && claim(cx, right)?;
            match both {
                true => both_ways(cx, depth, (left, right), names)?,
                false => None,
            }
        }
        Value::TupleTy(..) => {
            let quoted = quote(cx, depth, &ty, QuoteMode::Folded)?;
            let Some(Term::TupleTy(telescope, _)) = cx.store().term(quoted) else {
                return Ok(None);
            };
            let left = force_at(cx, *left, rec)?;
            let right = force_at(cx, *right, rec)?;
            let fields = |cx: &Cx<'r>, side: &Value<'r>, count: usize| match side {
                Value::Tuple(_, fields) => Ok(fields.to_vec()),
                _ => (0..count)
                    .map(|place| project(cx, *side, crate::count(place), Name(0)))
                    .collect(),
            };
            let count = cx.store().telescope_len(telescope) as usize;
            let (mine, theirs) = (fields(cx, &left, count)?, fields(cx, &right, count)?);
            let binders = cx
                .store()
                .telescope(telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let fields = Fields {
                outer: identity(cx, depth),
                binders: &binders,
            };
            fields.equalities(cx, depth, eq, (&mine, &theirs), &mut *closer)?
        }
        // Two classes are equal where their values are `Equivalent`, and a
        // side not written as a class is stuck: a quotient has no eta
        // (`lang.md` 1.5).
        Value::TypeCon(id, args) if crate::quotient::is_quotient(cx.signature(), id) => {
            match (
                written(cx, *left, rec)?,
                written(cx, *right, rec)?,
                args.as_slice(),
            ) {
                (Some((_, mine)), Some((_, theirs)), [carrier, related, objective, ..]) => {
                    match (mine.last(), theirs.last()) {
                        (Some(one), Some(other)) => crate::quotient::equality(
                            cx,
                            depth,
                            (carrier, related, objective),
                            (one, other),
                        )?,
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        Value::TypeCon(..) => {
            // Two closed numbers are compared as numbers, not one `.Successor` at
            // a time (`lang.md` 2.11).
            if let (Value::Nat(one), Value::Nat(other)) =
                (force_at(cx, *left, rec)?, force_at(cx, *right, rec)?)
            {
                let former = if one == other { unit } else { empty };
                return Ok(Some(Value::TypeCon(former, cx.region().run(Vec::new()))));
            }
            let mut left_now = written(cx, *left, rec)?;
            let mut right_now = written(cx, *right, rec)?;
            // A side of a type of one constructor is that constructor of its
            // fields, by eta (`lang.md` 1.5 and 2.10): where the other side
            // is written with it, or neither is, the side is read through
            // its projections.
            if let Value::TypeCon(id, _) = ty
                && (left_now.is_none() || right_now.is_none())
                && let Some(only) = only_constructor(cx, id)?
            {
                if left_now.is_none() {
                    left_now = Some(by_eta(cx, only, left)?);
                }
                if right_now.is_none() {
                    right_now = Some(by_eta(cx, only, right)?);
                }
            }
            let (left, right) = (left_now, right_now);
            match (left, right) {
                (Some((one, mine)), Some((two, theirs))) if one == two => {
                    let Value::TypeCon(id, args) = ty else {
                        return Ok(None);
                    };
                    let decl = cx.signature().ctor(one).ok_or(CoreError::BadId)?;
                    let owner = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                    let params = cx.store().telescope_len(owner.params) as usize;
                    let binders = cx
                        .store()
                        .telescope(decl.fields)
                        .ok_or(CoreError::BadId)?
                        .to_vec();
                    if mine.len() != binders.len() || theirs.len() != binders.len() {
                        return Ok(None);
                    }
                    let fields = Fields {
                        outer: Env::empty().extend(cx.region(), args.iter().take(params).cloned()),
                        binders: &binders,
                    };
                    fields.equalities(cx, depth, eq, (&mine, &theirs), &mut *closer)?
                }
                (Some(_), Some(_)) => Some(term_of_former(cx, empty)),
                _ => None,
            }
        }
        Value::Sort(..) => {
            let one = force_at(cx, *left, rec)?;
            let other = force_at(cx, *right, rec)?;
            match (&one, &other) {
                (Value::Pi(..), Value::Pi(..)) => {
                    let sort = quote(cx, depth, &ty, QuoteMode::Folded)?;
                    let empty = term_of_former(cx, empty);
                    Rows::new(eq, sort, depth).functions(cx, (&one, &other), empty)?
                }
                (Value::TupleTy(..), Value::TupleTy(..)) => {
                    let sort = quote(cx, depth, &ty, QuoteMode::Folded)?;
                    let empty = term_of_former(cx, empty);
                    Rows::new(eq, sort, depth).tuples(cx, (&one, &other), empty)?
                }
                _ => match (former(cx, one, rec)?, former(cx, other, rec)?) {
                    (Some(one), Some(two)) if one != two => Some(term_of_former(cx, empty)),
                    _ => None,
                },
            }
        }
        _ => match (force_at(cx, *left, rec)?, force_at(cx, *right, rec)?) {
            (Value::Integer(one, mine), Value::Integer(two, theirs))
                if one == two && mine != theirs =>
            {
                Some(term_of_former(cx, empty))
            }
            _ => numbers_of_words(cx, depth, eq, &ty, (left, right), rec)?,
        },
    };
    let Some(term) = built else {
        return Ok(None);
    };
    let env = identity(cx, depth);
    eval_at(cx, &env, term, rec).map(Some)
}

/// The type of the field `field` of `proof`, a proof of `Equal(ty, left,
/// right)`, where the equality computes to a tuple: the equality of that
/// field of the two sides, read without writing a term. `None` where it
/// computes to no tuple. Where the field's type mentions an earlier field,
/// the field of the left side is cast along `proof` itself: what a proof is
/// is never read, and the typing pass reads the row as [`unfold_eq`] writes
/// it.
///
/// # Cost
///
/// Forces the type and the two sides, evaluates the type of the field at
/// each side, and walks its term once to see whether it mentions an earlier
/// field.
///
/// # Called by
///
/// `crate::check::typing::field_type_at`.
pub fn field_of_eq<'r>(
    cx: &Cx<'r>,
    proof: &Value<'r>,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    field: u32,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        return Ok(None);
    };
    let place = field as usize;
    let (outer, binders, mine, theirs) = match force_at(cx, *ty, rec)? {
        Value::TupleTy(closure, _) => {
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let side = |side: &Value<'r>| -> Result<Vec<Value<'r>>, CoreError> {
                match force_at(cx, *side, rec)? {
                    Value::Tuple(_, fields) => Ok(fields.to_vec()),
                    other => (0..binders.len())
                        .map(|at| project(cx, other, crate::count(at), binders[at].name))
                        .collect(),
                }
            };
            let (mine, theirs) = (side(left)?, side(right)?);
            (closure.env, binders, mine, theirs)
        }
        Value::TypeCon(id, args) => {
            let (Some((one, mine)), Some((two, theirs))) =
                (written(cx, *left, rec)?, written(cx, *right, rec)?)
            else {
                return Ok(None);
            };
            if one != two {
                return Ok(None);
            }
            let decl = cx.signature().ctor(one).ok_or(CoreError::BadId)?;
            let owner = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(owner.params) as usize;
            let binders = cx
                .store()
                .telescope(decl.fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let outer = Env::empty().extend(cx.region(), args.iter().take(params).cloned());
            (outer, binders, mine, theirs)
        }
        _ => return Ok(None),
    };
    let (Some(binder), Some(one), Some(other)) =
        (binders.get(place), mine.get(place), theirs.get(place))
    else {
        return Ok(None);
    };
    let right_env = outer.extend(cx.region(), theirs.iter().take(place).cloned());
    let there = eval_at(cx, &right_env, binder.ty, rec)?;
    let one = match mentions_below(cx, binder.ty, field, 0, 0)? {
        false => *one,
        true => {
            let left_env = outer.extend(cx.region(), mine.iter().take(place).cloned());
            let here = eval_at(cx, &left_env, binder.ty, rec)?;
            cast_of(cx, (here, there), *proof, *one, rec)?
        }
    };
    Ok(Some(Value::TypeCon(
        eq,
        cx.region().run(vec![there, one, *other]),
    )))
}

/// The rows of `Equal` between two function types and between two tuple
/// types (`lang.md` 1.5), written as terms. Every term is placed by the
/// absolute levels of the variables it names, so a term moved under new
/// binders and `let`s keeps naming what it named.
struct Rows {
    /// The former `Equal`.
    eq: TypeConId,
    /// The sort the two types are compared at, written where the equality
    /// stands; every equality of the row is at it.
    sort: TermId,
    /// Where the equality stands.
    depth: Lvl,
}

impl Rows {
    fn new(eq: TypeConId, sort: TermId, depth: Lvl) -> Rows {
        Rows { eq, sort, depth }
    }

    /// The outer scope, as levels.
    fn outer(&self) -> Vec<Lvl> {
        (0..self.depth.0).map(Lvl).collect()
    }

    /// `term`, written under the scope `scope` (one level for each of its
    /// variables, the outermost first), placed at `depth`.
    fn place(
        &self,
        cx: &mut Cx<'_>,
        term: TermId,
        scope: &[Lvl],
        depth: Lvl,
    ) -> Result<TermId, CoreError> {
        place_term(cx, term, scope, depth)
    }

    /// The variable at `level`, read at `depth`.
    fn var(cx: &mut Cx<'_>, level: Lvl, depth: Lvl) -> Result<TermId, CoreError> {
        let index = depth
            .0
            .checked_sub(level.0.saturating_add(1))
            .ok_or(CoreError::BadId)?;
        Ok(cx.store_mut().add(Term::Var(Ix(index)), Origin::CHECKER))
    }

    /// `head(arguments)`, or `head` alone with no argument.
    fn applied(cx: &mut Cx<'_>, head: TermId, args: &[TermId]) -> TermId {
        if args.is_empty() {
            return head;
        }
        let args = cx.store_mut().add_terms(args);
        cx.store_mut().add(Term::App(head, args), Origin::CHECKER)
    }

    /// `Equal(sort, one, other)` at `depth`.
    fn equation(
        &self,
        cx: &mut Cx<'_>,
        (one, other): (TermId, TermId),
        depth: Lvl,
    ) -> Result<TermId, CoreError> {
        let sort = self.place(cx, self.sort, &self.outer(), depth)?;
        Ok(equation(cx, self.eq, [sort, one, other]))
    }

    /// The row of two function types of one count of binders and of one
    /// kind: the equality of each parameter type, from the target's to the
    /// source's, under the earlier parameters of the target cast back, and
    /// the equality of the results under all of them. `Empty` for another
    /// count; two kinds written apart do not compute.
    fn functions<'r>(
        &self,
        cx: &mut Cx<'r>,
        (left, right): (&Value<'r>, &Value<'r>),
        empty: TermId,
    ) -> Result<Option<TermId>, CoreError> {
        let (Value::Pi(_, mine), Value::Pi(_, theirs)) = (left, right) else {
            return Ok(None);
        };
        // Two kinds written apart are one where conversion makes them one: a
        // written `ghost function` and one whose computed class is `ghost`
        // (`lang.md` 2.5). Two kinds that are certainly apart never convert,
        // so they are unequal; a computed class not known yet may be either
        // at an instance, and the equality stays as it is written.
        if mine != theirs {
            match kinds_apart(cx, self.depth, (left, *mine), (right, *theirs))? {
                Some(true) => return Ok(Some(empty)),
                Some(false) => {}
                None => return Ok(None),
            }
        }
        let one = quote(cx, self.depth, left, QuoteMode::Folded)?;
        let other = quote(cx, self.depth, right, QuoteMode::Folded)?;
        let (Some(Term::Pi(source, result, _)), Some(Term::Pi(target, result_there, _))) =
            (cx.store().term(one), cx.store().term(other))
        else {
            return Ok(None);
        };
        let source = cx
            .store()
            .telescope(source)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let target = cx
            .store()
            .telescope(target)
            .ok_or(CoreError::BadId)?
            .to_vec();
        if source.len() != target.len() {
            return Ok(Some(empty));
        }
        let count = source.len();
        let outer = self.outer();
        let mut fields = Vec::with_capacity(count.saturating_add(1));
        for at in 0..=count {
            // The field stands under the fields before it.
            let here = Lvl(self.depth.0.saturating_add(crate::count(at)));
            let params = if at < count { at } else { count };
            // The parameters of the target, then the parameters of the
            // source cast back to them, as `let`s.
            let ys: Vec<Lvl> = (0..params)
                .map(|place| Lvl(here.0.saturating_add(crate::count(place))))
                .collect();
            let mut binders = Vec::with_capacity(params);
            for (place, y) in ys.iter().enumerate() {
                let mut scope = outer.clone();
                scope.extend_from_slice(&ys[..place]);
                let ty = self.place(cx, target[place].ty, &scope, *y)?;
                binders.push(Binder::new(target[place].name, ty, Written::None, false));
            }
            let lets = Lvl(here.0.saturating_add(crate::count(params)));
            let xs: Vec<Lvl> = (0..params)
                .map(|place| Lvl(lets.0.saturating_add(crate::count(place))))
                .collect();
            let inner = Lvl(lets.0.saturating_add(crate::count(params)));
            let body = if at < count {
                let mut there = outer.clone();
                there.extend_from_slice(&ys);
                let mut back = outer.clone();
                back.extend_from_slice(&xs);
                let one = self.place(cx, target[at].ty, &there, inner)?;
                let other = self.place(cx, source[at].ty, &back, inner)?;
                self.equation(cx, (one, other), inner)?
            } else {
                let mut back = outer.clone();
                back.extend_from_slice(&xs);
                let mut there = outer.clone();
                there.extend_from_slice(&ys);
                let one = self.place(cx, result, &back, inner)?;
                let other = self.place(cx, result_there, &there, inner)?;
                self.equation(cx, (one, other), inner)?
            };
            // The `let`s, innermost first: `x_j` is the target's parameter
            // `y_j` cast back along the field `d_j` at the earlier ones.
            let mut body = body;
            for place in (0..params).rev() {
                let at_let = xs[place];
                let mut there = outer.clone();
                there.extend_from_slice(&ys[..place]);
                let mut back = outer.clone();
                back.extend_from_slice(&xs[..place]);
                let from = self.place(cx, target[place].ty, &there, at_let)?;
                let to = self.place(cx, source[place].ty, &back, at_let)?;
                let field = Self::var(
                    cx,
                    Lvl(self.depth.0.saturating_add(crate::count(place))),
                    at_let,
                )?;
                let earlier: Vec<TermId> = ys[..place]
                    .iter()
                    .map(|y| Self::var(cx, *y, at_let))
                    .collect::<Result<_, _>>()?;
                let proof = Self::applied(cx, field, &earlier);
                let value = Self::var(cx, ys[place], at_let)?;
                let cast = cx.store_mut().add_cast(
                    crate::term::CastData {
                        from,
                        to,
                        eq: proof,
                        value,
                    },
                    Origin::CHECKER,
                );
                let id = cx.store_mut().add_let(crate::term::LetData {
                    name: source[place].name,
                    ty: to,
                    written: Written::None,
                    value: cast,
                    body,
                });
                body = cx.store_mut().add(Term::Let(id), Origin::CHECKER);
            }
            let ty = match params {
                0 => body,
                _ => {
                    let telescope = cx.store_mut().add_telescope(&binders);
                    cx.store_mut()
                        .add(Term::Pi(telescope, body, PiClass::Zero), Origin::CHECKER)
                }
            };
            let name = match target.get(at) {
                Some(binder) => binder.name,
                None => Name(0),
            };
            fields.push(Binder::new(name, ty, Written::None, false));
        }
        let telescope = cx.store_mut().add_telescope(&fields);
        Ok(Some(
            cx.store_mut()
                .add(Term::TupleTy(telescope, None), Origin::CHECKER),
        ))
    }

    /// The row of two tuple types of one length: the equality of each field
    /// type, under the earlier fields of the source and their casts forward.
    /// `Empty` for another length, or where one is a some-type and the
    /// other is not.
    fn tuples<'r>(
        &self,
        cx: &mut Cx<'r>,
        (left, right): (&Value<'r>, &Value<'r>),
        empty: TermId,
    ) -> Result<Option<TermId>, CoreError> {
        let one = quote(cx, self.depth, left, QuoteMode::Folded)?;
        let other = quote(cx, self.depth, right, QuoteMode::Folded)?;
        let (Some(Term::TupleTy(source, _)), Some(Term::TupleTy(target, _))) =
            (cx.store().term(one), cx.store().term(other))
        else {
            return Ok(None);
        };
        let source = cx
            .store()
            .telescope(source)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let target = cx
            .store()
            .telescope(target)
            .ok_or(CoreError::BadId)?
            .to_vec();
        if source.len() != target.len()
            || crate::check::tokens::is_some_type(cx, &source)
                != crate::check::tokens::is_some_type(cx, &target)
        {
            return Ok(Some(empty));
        }
        let outer = self.outer();
        let mut fields = Vec::with_capacity(source.len());
        for at in 0..source.len() {
            let here = Lvl(self.depth.0.saturating_add(crate::count(at)));
            // The earlier fields of the source, then their casts forward.
            let xs: Vec<Lvl> = (0..at)
                .map(|place| Lvl(here.0.saturating_add(crate::count(place))))
                .collect();
            let mut binders = Vec::with_capacity(at);
            for (place, x) in xs.iter().enumerate() {
                let mut scope = outer.clone();
                scope.extend_from_slice(&xs[..place]);
                let ty = self.place(cx, source[place].ty, &scope, *x)?;
                binders.push(Binder::new(source[place].name, ty, Written::None, false));
            }
            let lets = Lvl(here.0.saturating_add(crate::count(at)));
            let forth: Vec<Lvl> = (0..at)
                .map(|place| Lvl(lets.0.saturating_add(crate::count(place))))
                .collect();
            let inner = Lvl(lets.0.saturating_add(crate::count(at)));
            let mut mine_scope = outer.clone();
            mine_scope.extend_from_slice(&xs);
            let mut theirs_scope = outer.clone();
            theirs_scope.extend_from_slice(&forth);
            let one = self.place(cx, source[at].ty, &mine_scope, inner)?;
            let other = self.place(cx, target[at].ty, &theirs_scope, inner)?;
            let mut body = self.equation(cx, (one, other), inner)?;
            for place in (0..at).rev() {
                let at_let = forth[place];
                let mut mine = outer.clone();
                mine.extend_from_slice(&xs[..place]);
                let mut theirs = outer.clone();
                theirs.extend_from_slice(&forth[..place]);
                let from = self.place(cx, source[place].ty, &mine, at_let)?;
                let to = self.place(cx, target[place].ty, &theirs, at_let)?;
                let field = Self::var(
                    cx,
                    Lvl(self.depth.0.saturating_add(crate::count(place))),
                    at_let,
                )?;
                let earlier: Vec<TermId> = xs[..place]
                    .iter()
                    .map(|x| Self::var(cx, *x, at_let))
                    .collect::<Result<_, _>>()?;
                let proof = Self::applied(cx, field, &earlier);
                let value = Self::var(cx, xs[place], at_let)?;
                let cast = cx.store_mut().add_cast(
                    crate::term::CastData {
                        from,
                        to,
                        eq: proof,
                        value,
                    },
                    Origin::CHECKER,
                );
                let id = cx.store_mut().add_let(crate::term::LetData {
                    name: target[place].name,
                    ty: to,
                    written: Written::None,
                    value: cast,
                    body,
                });
                body = cx.store_mut().add(Term::Let(id), Origin::CHECKER);
            }
            let ty = match at {
                0 => body,
                _ => {
                    let telescope = cx.store_mut().add_telescope(&binders);
                    cx.store_mut()
                        .add(Term::Pi(telescope, body, PiClass::Zero), Origin::CHECKER)
                }
            };
            fields.push(Binder::new(source[at].name, ty, Written::None, false));
        }
        let telescope = cx.store_mut().add_telescope(&fields);
        Ok(Some(
            cx.store_mut()
                .add(Term::TupleTy(telescope, None), Origin::CHECKER),
        ))
    }
}

/// `term`, written under the scope `scope` (one level for each of its
/// variables, the outermost first), placed at `depth`.
fn place_term(
    cx: &mut Cx<'_>,
    term: TermId,
    scope: &[Lvl],
    depth: Lvl,
) -> Result<TermId, CoreError> {
    let len = crate::count(scope.len());
    crate::weaken::rename(cx, term, Lvl(len), &mut |Ix(ix)| {
        let place = len
            .checked_sub(ix.saturating_add(1))
            .ok_or(CoreError::BadId)?;
        let level = scope.get(place as usize).ok_or(CoreError::BadId)?;
        let index = depth
            .0
            .checked_sub(level.0.saturating_add(1))
            .ok_or(CoreError::BadId)?;
        Ok(Ix(index))
    })
}

/// Whether two function types of two classes written apart are of two
/// kinds: `Some(false)` where they are one kind, a written `ghost function`
/// and one whose computed class is `ghost`; `Some(true)` where they are
/// certainly two; `None` where the computed class is not known yet.
fn kinds_apart<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    (left, mine): (&Value<'r>, PiClass),
    (right, theirs): (&Value<'r>, PiClass),
) -> Result<Option<bool>, CoreError> {
    let computed = match (mine, theirs) {
        (PiClass::Zero, PiClass::Computed) => right,
        (PiClass::Computed, PiClass::Zero) => left,
        _ => return Ok(Some(true)),
    };
    let lookup = |level: Lvl| cx.local_type(level);
    // The computed class follows the class of the result, which a variable
    // may leave unknown until an instance: the function is not known to run
    // then, whatever the class of the whole reads.
    let Value::Pi(closure, _) = computed else {
        return Ok(None);
    };
    let count = cx.store().telescope_len(closure.telescope);
    let fresh: Vec<Value<'r>> = (0..count)
        .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
        .collect();
    let result = crate::eval::close_body(cx, closure, &fresh, 0)?;
    let inside = Locals::Lookup(Lvl(depth.0.saturating_add(count)), &lookup);
    if crate::class::class_of(cx, inside, &result)? == crate::class::Class4::Unknown {
        return Ok(None);
    }
    let locals = Locals::Lookup(depth, &lookup);
    Ok(match crate::class::class_of(cx, locals, computed)? {
        crate::class::Class4::Zero => Some(false),
        crate::class::Class4::Unknown => None,
        _ => Some(true),
    })
}

/// The environment in which a term written at `depth` reads each variable
/// as itself.
fn identity<'r>(cx: &Cx<'r>, depth: Lvl) -> Env<'r> {
    Env::empty().extend(
        cx.region(),
        (0..depth.0).map(|level| Value::var(Lvl(level))),
    )
}

/// The row of an integer type, `FixedInteger(sign, width)`: the equality of the
/// numbers of the two sides, read by `natural` where the sign is `.Unsigned`
/// and by `integer` otherwise. The reading is injective at a fixed width, so the
/// row holds exactly when the two sides are one value (`lang.md` 1.5).
///
/// # Cost
///
/// One force of the sign and a quote of the keys and of each side at
/// `depth`.
fn numbers_of_words<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    eq: TypeConId,
    ty: &Value<'r>,
    (left, right): (&Value<'r>, &Value<'r>),
    rec: u32,
) -> Result<Option<TermId>, CoreError> {
    let Some((sign, width)) = crate::integer::keys_at(cx, ty, rec)? else {
        return Ok(None);
    };
    let builtins = *cx.signature().builtins();
    let unsigned = crate::integer::sign_at(cx, &sign, rec)? == Some(crate::integer::Sign::Unsigned);
    let (reader, number) = match unsigned {
        true => (Known::FixedIntegersNatural, Known::PreludeNatural),
        false => (Known::FixedIntegersInteger, Known::PreludeInteger),
    };
    let (Some(read), Some(number)) = (builtins.global(reader), builtins.type_con(number)) else {
        return Ok(None);
    };
    let sign = quote(cx, depth, &sign, QuoteMode::Folded)?;
    let width = quote(cx, depth, &width, QuoteMode::Folded)?;
    let read_of = |cx: &mut Cx<'r>, side: &Value<'r>| -> Result<TermId, CoreError> {
        let side = quote(cx, depth, side, QuoteMode::Folded)?;
        let head = cx.store_mut().add(Term::global(read), Origin::CHECKER);
        let args = match unsigned {
            true => cx.store_mut().add_terms(&[width, side]),
            false => cx.store_mut().add_terms(&[sign, width, side]),
        };
        Ok(cx.store_mut().add(Term::App(head, args), Origin::CHECKER))
    };
    let one = read_of(cx, left)?;
    let other = read_of(cx, right)?;
    let number = term_of_former(cx, number);
    Ok(Some(equation(cx, eq, [number, one, other])))
}

/// A former applied to nothing, as a term.
fn term_of_former(cx: &mut Cx<'_>, id: TypeConId) -> TermId {
    cx.store_mut().add(Term::TypeCon(id), Origin::CHECKER)
}

/// `Equal(ty, left, right)` as a term.
fn equation(cx: &mut Cx<'_>, eq: TypeConId, parts: [TermId; 3]) -> TermId {
    let head = cx.store_mut().add(Term::TypeCon(eq), Origin::CHECKER);
    let args = cx.store_mut().add_terms(&parts);
    cx.store_mut().add(Term::App(head, args), Origin::CHECKER)
}

/// The row of a function type: the equality of the two sides at every
/// argument, over the binders of the type as they are written.
fn pointwise<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    eq: TypeConId,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
) -> Result<Option<TermId>, CoreError> {
    let quoted = quote(cx, depth, ty, QuoteMode::Folded)?;
    let Some(Term::Pi(telescope, result, _)) = cx.store().term(quoted) else {
        return Ok(None);
    };
    let count = cx.store().telescope_len(telescope);
    let under = Lvl(depth.0.saturating_add(count));
    let vars: Vec<TermId> = (0..count)
        .rev()
        .map(|ix| cx.store_mut().add(Term::Var(Ix(ix)), Origin::CHECKER))
        .collect();
    let mut applied = [result; 3];
    for (place, side) in [left, right].into_iter().enumerate() {
        let head = quote(cx, under, side, QuoteMode::Folded)?;
        let args = cx.store_mut().add_terms(&vars);
        applied[place.saturating_add(1)] =
            cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
    }
    let body = equation(cx, eq, applied);
    Ok(Some(cx.store_mut().add(
        Term::Pi(telescope, body, PiClass::Zero),
        Origin::CHECKER,
    )))
}

/// The row of `proposition Type`: each claim implies the other.
fn both_ways<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (left, right): (&Value<'r>, &Value<'r>),
    [to, back, p, q]: EqNames,
) -> Result<Option<TermId>, CoreError> {
    let one = Lvl(depth.0.saturating_add(1));
    let implies = |cx: &mut Cx<'r>, at: Lvl, name: Name, from: &Value<'r>, into: &Value<'r>| {
        let from = quote(cx, at, from, QuoteMode::Folded)?;
        let into = quote(cx, Lvl(at.0.saturating_add(1)), into, QuoteMode::Folded)?;
        let telescope =
            cx.store_mut()
                .add_telescope(&[Binder::new(name, from, Written::None, false)]);
        Ok::<_, CoreError>(cx.store_mut().add(
            Term::Pi(telescope, into, PiClass::Computed),
            Origin::CHECKER,
        ))
    };
    let forth = implies(cx, depth, p, left, right)?;
    let again = implies(cx, one, q, right, left)?;
    let telescope = cx.store_mut().add_telescope(&[
        Binder::new(to, forth, Written::None, false),
        Binder::new(back, again, Written::None, false),
    ]);
    Ok(Some(
        cx.store_mut()
            .add(Term::TupleTy(telescope, None), Origin::CHECKER),
    ))
}

/// The fields of a tuple type or of one constructor, with what their types
/// stand under.
struct Fields<'a, 'r> {
    /// What the type of each field stands under before the fields: the
    /// scope of the tuple type, or the parameters of the `type`.
    outer: Env<'r>,
    /// The fields, each type under `outer` and the fields before it.
    binders: &'a [Binder],
}

impl<'r> Fields<'_, 'r> {
    /// The tuple of the equalities of the fields of two sides, field by
    /// field. A field whose type mentions no earlier field is the equality
    /// of the two fields at that type. Any other is the equality, at its type
    /// at the fields of the right side, of the field of the left side cast
    /// there and the field of the right side; the cast is along
    /// `ap(function (p: Prefix) { T(p) }, (a..), (b..), (e..))`, where
    /// `Prefix` is the tuple type of the earlier fields and `(e..)` the
    /// earlier fields of this tuple, which prove the equality of the two
    /// tuples of earlier fields by this same row.
    ///
    /// # Cost
    ///
    /// For each field, its type evaluated at each side and quoted; for a
    /// field whose type mentions an earlier field, the earlier fields
    /// quoted and the equalities before it written again under it: quadratic
    /// in the number of fields.
    fn equalities(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        eq: TypeConId,
        (mine, theirs): (&[Value<'r>], &[Value<'r>]),
        closer: &mut dyn FamilyCloser<'r>,
    ) -> Result<Option<TermId>, CoreError> {
        let binders = self.binders;
        if mine.len() != binders.len() || theirs.len() != binders.len() {
            return Ok(None);
        }
        let mut made: Vec<Binder> = Vec::with_capacity(binders.len());
        for (place, binder) in binders.iter().enumerate() {
            let earlier = crate::count(place);
            let at = Lvl(depth.0.saturating_add(earlier));
            let left_env = self
                .outer
                .extend(cx.region(), mine[..place].iter().cloned());
            let right_env = self
                .outer
                .extend(cx.region(), theirs[..place].iter().cloned());
            let there = eval_at(cx, &right_env, binder.ty, 0)?;
            let to = quote(cx, at, &there, QuoteMode::Folded)?;
            let one = quote(cx, at, &mine[place], QuoteMode::Folded)?;
            let other = quote(cx, at, &theirs[place], QuoteMode::Folded)?;
            if !mentions_below(cx, binder.ty, earlier, 0, 0)? {
                let ty = equation(cx, eq, [to, one, other]);
                made.push(Binder::new(binder.name, ty, Written::None, false));
                continue;
            }
            let here = eval_at(cx, &left_env, binder.ty, 0)?;
            let from = quote(cx, at, &here, QuoteMode::Folded)?;
            let proof = self.along(cx, (depth, place), (mine, theirs), &made, &mut *closer)?;
            let cast = cx.store_mut().add_cast(
                crate::term::CastData {
                    from,
                    to,
                    eq: proof,
                    value: one,
                },
                Origin::CHECKER,
            );
            let ty = equation(cx, eq, [to, cast, other]);
            made.push(Binder::new(binder.name, ty, Written::None, false));
        }
        let telescope = cx.store_mut().add_telescope(&made);
        Ok(Some(
            cx.store_mut()
                .add(Term::TupleTy(telescope, None), Origin::CHECKER),
        ))
    }

    /// The proof that the type of the field at `place` is one at the earlier
    /// fields of the two sides, written where that field of the row stands:
    /// `ap` of the type over the tuple of the earlier fields, along the
    /// tuple of the earlier fields of the row, `made`.
    fn along(
        &self,
        cx: &mut Cx<'r>,
        (depth, place): (Lvl, usize),
        (mine, theirs): (&[Value<'r>], &[Value<'r>]),
        made: &[Binder],
        closer: &mut dyn FamilyCloser<'r>,
    ) -> Result<TermId, CoreError> {
        let binders = self.binders;
        let earlier = crate::count(place);
        let at = Lvl(depth.0.saturating_add(earlier));
        // The family and the two tuples name none of the earlier fields of
        // the row, so they are written where the equality stands.
        let prefix = cx.store_mut().add_telescope(&binders[..place]);
        let prefix = cx
            .store_mut()
            .add(Term::TupleTy(prefix, None), Origin::CHECKER);
        let prefix = eval_at(cx, &self.outer, prefix, 0)?;
        let prefix = quote(cx, depth, &prefix, QuoteMode::Folded)?;
        // The type as a function of the tuple of the earlier fields.
        let whole = Value::var(depth);
        let mut env = self.outer;
        for (field, binder) in binders[..place].iter().enumerate() {
            let value = project(cx, whole, crate::count(field), binder.name)?;
            env = env.push(cx.region(), value);
        }
        let body = eval_at(cx, &env, binders[place].ty, 0)?;
        let body = quote(cx, Lvl(depth.0.saturating_add(1)), &body, QuoteMode::Folded)?;
        let parameter =
            cx.store_mut()
                .add_telescope(&[Binder::new(Name(0), prefix, Written::None, false)]);
        let family = cx
            .store_mut()
            .add(Term::Lam(parameter, body), Origin::CHECKER);
        let tuple = |cx: &mut Cx<'r>, ty: TermId, fields: &[TermId]| {
            let fields = cx.store_mut().add_terms(fields);
            cx.store_mut().add(Term::Tuple(ty, fields), Origin::CHECKER)
        };
        let quoted =
            |cx: &mut Cx<'r>, side: &[Value<'r>], at: Lvl| -> Result<Vec<TermId>, CoreError> {
                side[..place]
                    .iter()
                    .map(|field| quote(cx, at, field, QuoteMode::Folded))
                    .collect()
            };
        let left = quoted(cx, mine, depth)?;
        let left = tuple(cx, prefix, &left);
        let right = quoted(cx, theirs, depth)?;
        let right = tuple(cx, prefix, &right);
        // Where the family names a value the capture rule keeps out of a
        // lambda, it is closed over it (`lang.md` 2.5).
        let closed = closer.close(cx, family, prefix)?;
        let up = |cx: &mut Cx<'r>, term: TermId| crate::weaken::weaken(cx, term, depth, earlier);
        let (family, left, right) = (up(cx, family)?, up(cx, left)?, up(cx, right)?);
        // The earlier fields of the row, as a tuple of the row of the
        // earlier fields: each type moved from where the row writes it to
        // where the tuple type does.
        let outer: Vec<Lvl> = (0..depth.0).map(Lvl).collect();
        let mut row = Vec::with_capacity(place);
        for (field, binder) in made.iter().enumerate() {
            let mut scope = outer.clone();
            scope.extend((0..field).map(|before| Lvl(at.0.saturating_add(crate::count(before)))));
            let ty = place_term(
                cx,
                binder.ty,
                &scope,
                Lvl(at.0.saturating_add(crate::count(field))),
            )?;
            row.push(Binder::new(binder.name, ty, Written::None, false));
        }
        let row = cx.store_mut().add_telescope(&row);
        let row = cx
            .store_mut()
            .add(Term::TupleTy(row, None), Origin::CHECKER);
        let proofs: Vec<TermId> = (0..earlier)
            .map(|field| Rows::var(cx, Lvl(depth.0.saturating_add(field)), at))
            .collect::<Result<_, _>>()?;
        let proofs = tuple(cx, row, &proofs);
        match closed {
            Some(closed) => {
                let closed = closed.weakened(cx, depth, earlier)?;
                closed_ap(
                    cx,
                    &closed,
                    [left, right, proofs],
                    (at, [Name(0), Name(0)]),
                    Origin::CHECKER,
                )
            }
            None => Ok(cx.store_mut().add_ap(
                crate::term::ApData {
                    family,
                    left,
                    right,
                    eq: proofs,
                },
                Origin::CHECKER,
            )),
        }
    }
}

/// A family closed over the values of the scope it named that the capture
/// rule keeps out of a lambda (`lang.md` 2.5), as terms where the family
/// stands.
#[derive(Clone, Copy, Debug)]
pub struct ClosedFamily {
    /// The tuple type of the values, each field typed by the ones before.
    pub held_ty: TermId,
    /// The tuple of the values, as they stand in the scope.
    pub held: TermId,
    /// `function (held, x) { .. }`, which names none of them.
    pub function: TermId,
    /// The type of the family's binder, as `function (held) { .. }`.
    pub index: TermId,
}

impl ClosedFamily {
    /// The same, written `by` binders further in than `depth`.
    ///
    /// # Cost
    ///
    /// One [`crate::weaken::weaken`] of each of the four terms.
    pub fn weakened(&self, cx: &mut Cx<'_>, depth: Lvl, by: u32) -> Result<Self, CoreError> {
        Ok(ClosedFamily {
            held_ty: crate::weaken::weaken(cx, self.held_ty, depth, by)?,
            held: crate::weaken::weaken(cx, self.held, depth, by)?,
            function: crate::weaken::weaken(cx, self.function, depth, by)?,
            index: crate::weaken::weaken(cx, self.index, depth, by)?,
        })
    }
}

/// What closes the family of an `ap` the table writes, where the caller
/// knows the scope the rule reads (`lang.md` 2.5).
pub trait FamilyCloser<'r> {
    /// `family`, a function of one binder of type `index`, closed over what
    /// it names that the rule keeps out, or `None` where it names nothing
    /// of that kind.
    fn close(
        &mut self,
        cx: &mut Cx<'r>,
        family: TermId,
        index: TermId,
    ) -> Result<Option<ClosedFamily>, CoreError>;
}

/// The closer of a caller that writes nothing into the program: a family
/// stays as it is.
struct NoClosing;

impl<'r> FamilyCloser<'r> for NoClosing {
    fn close(
        &mut self,
        _: &mut Cx<'r>,
        _: TermId,
        _: TermId,
    ) -> Result<Option<ClosedFamily>, CoreError> {
        Ok(None)
    }
}

/// `ap(family, left, right, equal)` with the family closed: the `ap` of a
/// family over the pair of the values `closed` holds and its binder,
/// between the pairs of the values with each side, along the pair of
/// `.Reflexivity` and `equal`, which the equality of two pairs computes to (`lang.md`
/// 1.5). Every term stands at `depth`; `names` names the two fields of the
/// pair.
///
/// # Cost
///
/// A few terms written, and two [`crate::weaken::weaken`] walks of each of
/// `closed`'s terms and of the sides.
pub fn closed_ap(
    cx: &mut Cx<'_>,
    closed: &ClosedFamily,
    [left, right, eq]: [TermId; 3],
    (depth, [held_name, blank]): (Lvl, [Name; 2]),
    origin: Origin,
) -> Result<TermId, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(refl), Some(equal)) = (
        builtins.ctor(Known::PreludeEqualReflexivity),
        builtins.type_con(Known::PreludeEqual),
    ) else {
        return Err(CoreError::Malformed);
    };
    let apply = |cx: &mut Cx<'_>, head: TermId, args: &[TermId]| {
        let range = cx.store_mut().add_terms(args);
        cx.store_mut().add(Term::App(head, range), origin)
    };
    let up = |cx: &mut Cx<'_>, term: TermId| crate::weaken::weaken(cx, term, depth, 1);
    // `(held: H, x: index(held))`.
    let index_up = up(cx, closed.index)?;
    let first = cx.store_mut().add(Term::Var(Ix(0)), origin);
    let x_ty = apply(cx, index_up, &[first]);
    let pair = cx.store_mut().add_telescope(&[
        Binder::new(held_name, closed.held_ty, Written::None, false),
        Binder::new(blank, x_ty, Written::None, false),
    ]);
    let pair = cx.store_mut().add(Term::TupleTy(pair, None), origin);
    // `function (p: pair) { function(p.held, p.x) }`.
    let function = up(cx, closed.function)?;
    let whole = cx.store_mut().add(Term::Var(Ix(0)), origin);
    let held = cx.store_mut().add(Term::Proj(whole, 0, held_name), origin);
    let x = cx.store_mut().add(Term::Proj(whole, 1, blank), origin);
    let body = apply(cx, function, &[held, x]);
    let parameter = cx
        .store_mut()
        .add_telescope(&[Binder::new(blank, pair, Written::None, false)]);
    let family = cx.store_mut().add(Term::Lam(parameter, body), origin);
    let tuple = |cx: &mut Cx<'_>, ty: TermId, fields: &[TermId]| {
        let fields = cx.store_mut().add_terms(fields);
        cx.store_mut().add(Term::Tuple(ty, fields), origin)
    };
    let one = tuple(cx, pair, &[closed.held, left]);
    let other = tuple(cx, pair, &[closed.held, right]);
    // `(.Reflexivity, equal)`, typed as the equality of the two pairs computes.
    let former = cx.store_mut().add(Term::TypeCon(equal), origin);
    let first_ty = apply(cx, former, &[closed.held_ty, closed.held, closed.held]);
    let index_up = up(cx, closed.index)?;
    let held_up = up(cx, closed.held)?;
    let left_up = up(cx, left)?;
    let right_up = up(cx, right)?;
    let x_there = apply(cx, index_up, &[held_up]);
    let former_up = cx.store_mut().add(Term::TypeCon(equal), origin);
    let second_ty = apply(cx, former_up, &[x_there, left_up, right_up]);
    let row = cx.store_mut().add_telescope(&[
        Binder::new(held_name, first_ty, Written::None, false),
        Binder::new(blank, second_ty, Written::None, false),
    ]);
    let row = cx.store_mut().add(Term::TupleTy(row, None), origin);
    let reflexive = cx.store_mut().add(Term::Ctor(refl), origin);
    let reflexive = apply(cx, reflexive, &[closed.held_ty, closed.held]);
    let proof = tuple(cx, row, &[reflexive, eq]);
    let data = crate::term::ApData {
        family,
        left: one,
        right: other,
        eq: proof,
    };
    Ok(cx.store_mut().add_ap(data, origin))
}

/// A value written with a constructor, as that constructor and its fields:
/// a closed `Natural` is `.Zero` or `.Successor` of the number before it.
fn written<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    rec: u32,
) -> Result<Option<(crate::ids::CtorId, Vec<Value<'r>>)>, CoreError> {
    Ok(match force_at(cx, value, rec)? {
        Value::Ctor(id, args) => {
            let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
            let owner = cx
                .signature()
                .type_con(decl.type_con)
                .ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(owner.params) as usize;
            let fields = cx.store().telescope_len(decl.fields) as usize;
            if args.len() != params.saturating_add(fields) {
                return Ok(None);
            }
            Some((id, args.iter().skip(params).cloned().collect()))
        }
        Value::Nat(number) => {
            let builtins = cx.signature().builtins();
            match nat::pred(number.get()) {
                None => builtins
                    .ctor(Known::PreludeNaturalZero)
                    .map(|zero| (zero, Vec::new())),
                Some(before) => builtins
                    .ctor(Known::PreludeNaturalSuccessor)
                    .map(|succ| (succ, vec![Value::Nat(cx.region().nat(before))])),
            }
        }
        _ => None,
    })
}

/// The constructor of a `type` that has exactly one, with no index to
/// refine: what eta reads a value of it as.
fn only_constructor(cx: &Cx<'_>, id: TypeConId) -> Result<Option<crate::ids::CtorId>, CoreError> {
    let owner = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    Ok(match owner.ctors.as_slice() {
        [only] => Some(*only),
        _ => None,
    })
}

/// A value of a type of one constructor, `only`, as that constructor of its
/// projections.
fn by_eta<'r>(
    cx: &Cx<'r>,
    only: crate::ids::CtorId,
    side: &Value<'r>,
) -> Result<(crate::ids::CtorId, Vec<Value<'r>>), CoreError> {
    let decl = cx.signature().ctor(only).ok_or(CoreError::BadId)?;
    let count = cx.store().telescope_len(decl.fields) as usize;
    let fields = (0..count)
        .map(|place| project(cx, *side, crate::count(place), Name(0)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((only, fields))
}

/// The former a type is written with, where its head is one: a `type`, a
/// function type, a sort, a tuple type, an array, or a global with no body
/// whose type ends in a sort.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Former {
    Type(TypeConId),
    Function,
    Sort,
    Tuple,
    Array,
    Declared(GlobalId),
}

fn former<'r>(cx: &Cx<'r>, value: Value<'r>, rec: u32) -> Result<Option<Former>, CoreError> {
    Ok(match force_at(cx, value, rec)? {
        Value::TypeCon(id, _) => Some(Former::Type(id)),
        Value::Pi(..) => Some(Former::Function),
        Value::Sort(..) => Some(Former::Sort),
        Value::TupleTy(..) => Some(Former::Tuple),
        Value::Array(_) => Some(Former::Array),
        Value::Rigid(Head::Global(id, ..), _) => {
            let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
            match decl.body().is_none() && decl.kind != GlobalKind::Def {
                true => Some(Former::Declared(id)),
                false => None,
            }
        }
        _ => None,
    })
}

/// Whether `term`, standing under `under` binders past a telescope, names
/// one of the `below` binders of the telescope just before it. An unknown
/// may name any, so it counts as one.
fn mentions_below(
    cx: &Cx<'_>,
    term: TermId,
    below: u32,
    under: u32,
    rec: u32,
) -> Result<bool, CoreError> {
    if below == 0 {
        return Ok(false);
    }
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Var(Ix(ix)) => return Ok(ix >= under && ix < under.saturating_add(below)),
        Term::Meta(_) | Term::MetaIn(..) => return Ok(true),
        Term::Decided(_) => return Ok(false),
        _ => {}
    }
    for child in crate::children::children(cx.store(), cx.signature(), node)? {
        let deeper = under.saturating_add(child.binders);
        if mentions_below(cx, child.term, below, deeper, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}
