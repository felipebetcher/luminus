//! The walk over the formation of a type that five judgments share: `depth`
//! (`lang.md` 3.6), `Splits` (3.7), `Objective` (3.8), `NoMask` (4.8), and
//! whether a value of a type holds a code address (2.5, rule 6 of 1.3). Each
//! reads a type the
//! same way, and differs only in which fields count, the declared types it
//! names, a function type, a frame mark, and what it reads where its rules
//! do not decide. Those are the tables below the walk.
//!
//! The walk asks whether a type is clear of what the judgment looks for, and a
//! type is clear when each of its parts is: it is objective, it splits, it
//! mentions no mask, or it holds no code address. `depth` finds every part
//! clear and lists the bounds it meets on the way, in the order of the type.
//!
//! A `type` met again inside its own walk is `Self` only at the same former
//! and all the same parameters, the value parameters included, compared by
//! conversion. There it adds nothing, as 3.6 and 3.7 say. At other
//! parameters it is read again where the field stands. A `match` that does
//! not reduce, met again, is read by the same rule: what it gives depends on
//! what it takes apart. A reach that does not end stops at `MAX_OPEN`, or
//! at `MAX_READS` where it grows wider at each step, a limit of the compiler
//! (3.6), which is a refusal.

use lus_term::check::{CheckCode, CheckError, Datum};
use lus_term::store::Terms;
use num_bigint::BigUint;
use std::collections::BTreeMap;

use lus_term::check::Kind;
use lus_term::ids::{Class, GlobalId, Ix, Lvl, MatchId, Origin, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::Written;

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf};
use crate::typing::{Context, Local};
use crate::value::few;
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, forms, matching, objective};

/// How many instances of one former, or of one `match` that does not
/// reduce, the walk holds open at once. One more is refused with
/// `Why::Limit`: a reach that grows a parameter at each step never meets
/// `Self`, and 3.6 lets the compiler stop it. Every instance met is compared
/// with each open one of its head, so the limit also bounds that work.
const MAX_OPEN: usize = 64;

/// How many types one walk reads in all. A reach that grows its argument
/// at each step may grow it wider too, as `Self((a: T, b: T))` does, and
/// then each instance is read in more steps than the one before it: the
/// walk stops here, at the same limit as `MAX_OPEN`.
const MAX_READS: u32 = 1 << 16;

/// The head of an instance the walk holds open.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Head {
    Former(TypeConId),
    Match(MatchId),
}

/// A judgment that looks at a type.
#[derive(Clone, Copy)]
pub(crate) enum Judgment<'f> {
    /// `Objective` (3.8), with the facts the hole reads and how what it
    /// reads is held.
    Objective(&'f [Value], Held),
    /// `Splits` (3.7), with the facts the hole reads.
    Splits(&'f [Value]),
    /// That a value of the type holds no code address (2.5, rule 6 of 1.3).
    NoCode,
    /// That a value of the type holds no action by its type: no code
    /// address of a function type that takes or gives a value used once
    /// (rule 6 of 1.3).
    NoAction,
    /// That a value of the type holds no function type that runs with a
    /// binder chosen at compile time: a key, a `Type` binder or a binder of
    /// a family of types (2.15).
    NoChoice,
    /// `depth` (3.6), with the facts on a depth the hole reads: each
    /// `NaturalLessOrEqual(depth(P), e)` or a function type that ends in one.
    Depth(&'f [Value]),
    /// `NoMask` (4.8), with the facts the hole reads.
    NoMask(&'f [Value]),
    /// That a field of a `type` stores no mask (4.8, LUS4025): the walk of
    /// `NoMask`, where a part the rules do not decide mentions none.
    Stored,
}

/// How the value of a type that `Objective` reads is held.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Held {
    /// As its type says: a content, a hole of `Objective(P)`.
    AsIs,
    /// At `ghost`, as what a lambda captures (`lang.md` 2.5). A token held at
    /// `ghost` is no resource and gives no fact, so it counts as objective.
    AtZero,
}

/// One walk: the judgment, and the bounds `depth` met.
///
/// # Invariants
///
/// `reading` holds the formers and stuck `match`es the walk stands inside, the
/// outermost first, and is pushed and popped in pairs: on `Ok` it is as it was on
/// entry. `bounds` is written only by the judgment [`Judgment::Depth`]. `reads`
/// never goes down, so it bounds the work of the whole walk, not of one part.
/// `endless` is set only when `MAX_OPEN` or `MAX_READS` stopped the walk,
/// and cleared where the first `match` that does not reduce, under a
/// judgment of what a type mentions, takes that as no mention.
///
/// # Mirrors
///
/// `lus_core::walk::Walk`, the walk over the formation of a type of
/// `lang.md` 3.6 to 3.8 and 4.8.
pub(crate) struct Walk<'f> {
    judgment: Judgment<'f>,
    pub(crate) bounds: Vec<(Context, Value)>,
    /// What is being read, the outermost first: each former at the
    /// parameters that make `Self`, and each `match` that does not reduce,
    /// with the depth of the context it was opened in.
    reading: Vec<(Head, Value, Lvl)>,
    /// True once a reach met the limit of 3.6: it does not end.
    endless: bool,
    /// How many types the walk has read.
    reads: u32,
    /// True once a fact in scope said the judgment of a part.
    answered: bool,
    /// True once a `match` was taken as `Self` on a piece where other terms
    /// it closes over differ too ([`on_a_piece`]).
    assumed: bool,
    /// The depth of the context the walk was asked in: a variable at or
    /// above it is one the walk opened.
    start: Option<Lvl>,
    /// Each `type`, at parameters that name no variable the walk opened,
    /// that was read to its end: met again, it adds nothing (`lang.md`
    /// 3.6).
    read_through: Vec<(TypeConId, Value)>,
}

/// True when two applications of one former have, at some place, two
/// parameters that no conversion makes one: in head normal form each is a
/// variable with its eliminations, and the variables or the numbers of
/// eliminations differ. A former that grows a parameter at each step, as
/// `Self(natural_sum(lo, k))` does, meets each open instance with a longer chain of
/// calls; conversion compares two such chains call by call before it
/// unfolds them, and the head normal forms differ at once.
///
/// # Cost
///
/// One [`whnf`] of each parameter, kept with the value, so a parameter met
/// again costs nothing. Then a comparison of two variables and two lengths
/// per place.
///
/// # Invariants
///
/// True only where [`crate::conv::conv`] of the two is false: two stuck
/// variables are the same only at the same variable and spines of one
/// length (`lang.md` 2.3).
///
/// # Called by
///
/// `Walk::again`.
fn apart<S: Terms>(kernel: &mut Kernel<'_, S>, held: &Value, key: &Value) -> Result<bool, Refusal> {
    let (ValueKind::TypeCon(one, held, ..), ValueKind::TypeCon(other, given, ..)) =
        (held.kind(), key.kind())
    else {
        return Ok(false);
    };
    if one != other || held.len() != given.len() {
        return Ok(false);
    }
    for (left, right) in held.iter().zip(given.iter()) {
        let (left, right) = (whnf(kernel, left)?, whnf(kernel, right)?);
        if let (ValueKind::Var(at, spine), ValueKind::Var(other_at, other_spine)) =
            (left.kind(), right.kind())
            && (at != other_at || spine.len() != other_spine.len())
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The variable a `match` that does not reduce takes apart, when it is a
/// variable with nothing applied, and the environment of the `match`.
///
/// # Cost
///
/// Constant: one look at the value and its spine.
///
/// # Called by
///
/// `crate::formation::on_a_piece`.
fn stuck_on_variable(value: &Value) -> Option<(Lvl, MatchId, Env)> {
    let ValueKind::Var(lvl, spine) = value.kind() else {
        return None;
    };
    match spine.as_slice() {
        [Elim::Match(id, env)] => Some((*lvl, *id, env.clone())),
        _ => None,
    }
}

/// `Some` when `key` is the `match` `held` again, taking apart a piece of
/// what `held` takes apart: a variable that a branch of `held` bound, under
/// the context of depth `opened` that `held` was opened in, with the rest of
/// its environment the same. That is a recursive definition called on a
/// piece of its argument, as `AllFull` of the prelude calls itself on the
/// tail of its list: what it gives there is what it gives on the whole, by
/// induction on the value taken apart, so it is `Self` and adds nothing, as a
/// `type` met again at the same parameters does (`lang.md` 3.6).
///
/// A value that differs as a variable bound at or above `opened`, where the
/// one of `held` reduces no further, is a piece too: a definition by
/// recursion on two values calls itself on a piece of each.
///
/// With `past` true, another value of the environment may differ too, where
/// it reduces on neither side: read where no fact compares it with anything,
/// the branches read the same whichever value it is. The answer is then
/// `Some(true)`, and a fact that answers after it stops the walk.
///
/// # Cost
///
/// One [`conv`] per term the `match` closes over, and one more where the two
/// differ.
///
/// # Invariants
///
/// Answers yes only where `key` takes apart a variable bound at or above
/// `opened`, so a `match` on a value from outside the walk is read again.
///
/// # Mirrors
///
/// `lus_core::walk::Walk::on_a_piece`, a `match` met again on a piece of what
/// it takes apart (`lang.md` 3.6).
///
/// # Called by
///
/// `crate::formation::Walk::again`.
fn on_a_piece<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    held: &Value,
    opened: Lvl,
    key: &Value,
    past: bool,
) -> Result<Option<bool>, Refusal> {
    let (Some((whole, id, before)), Some((piece, again, after))) =
        (stuck_on_variable(held), stuck_on_variable(key))
    else {
        return Ok(None);
    };
    if id != again || piece.0 < opened.0 || before.len() != after.len() {
        return Ok(None);
    }
    let whole = Value::var(whole);
    let mut differs = false;
    for at in 0..before.len() {
        let (Some(one), Some(other)) = (before.get(Ix(at)), after.get(Ix(at))) else {
            return Ok(None);
        };
        if conv(kernel, cx.depth(), one, other)? {
            continue;
        }
        // Where the two differ, `held` has the whole and `key` a variable
        // bound inside the walk of `held`.
        let inside = matches!(other.kind(), ValueKind::Var(lvl, spine) if spine.is_empty() && lvl.0 >= opened.0);
        if inside && conv(kernel, cx.depth(), one, &whole)? {
            continue;
        }
        // A definition by recursion on more than one value takes each apart,
        // as `NaturalLessOrEqual` calls itself on the predecessors of both
        // its numbers: the other term is a variable a branch bound inside the
        // walk, of a term that reduces no further, and no fact in scope names
        // it. The induction holds for it as for the first (`lang.md` 3.6).
        if inside && neutral(kernel, one)? {
            continue;
        }
        if !past || !neutral(kernel, one)? || !neutral(kernel, other)? {
            return Ok(None);
        }
        differs = true;
    }
    Ok(Some(differs))
}

/// True when `value` reduces no further: in weak head normal form it is a
/// variable, a global that does not unfold, a local function waiting or a
/// decided hole, each with what waits on it.
fn neutral<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, value)?;
    Ok(matches!(
        normal.kind(),
        ValueKind::Var(..) | ValueKind::Global(..) | ValueKind::Fix(..) | ValueKind::Decided(..)
    ))
}

impl<'f> Walk<'f> {
    /// Starts a walk for `judgment`, with nothing open and no bound met.
    ///
    /// # Cost
    ///
    /// Constant time: allocates nothing.
    pub(crate) fn new(judgment: Judgment<'f>) -> Self {
        Walk {
            judgment,
            bounds: Vec::new(),
            reading: Vec::new(),
            endless: false,
            reads: 0,
            answered: false,
            assumed: false,
            start: None,
            read_through: Vec::new(),
        }
    }

    /// True when the type `ty`, under the locals of `cx`, is clear, one
    /// step deeper: a type nested past the kernel's depth is `Why::Limit`.
    ///
    /// # Cost
    ///
    /// Reads the type as a tree, once: a `type` constructor by constructor and
    /// field by field, a function type or a tuple type at its binders and
    /// result, a stuck `match` branch by branch. Each part costs a
    /// [`crate::eval::whnf`] of its own and, for each binder of a telescope,
    /// one [`crate::eval::binder_type`] and one push on a context (shared,
    /// constant time). A `type` or a stuck `match` met again is compared with
    /// each instance of its head that is open, by `apart` and then, where no
    /// parameter is apart, by [`crate::conv::conv`]: at
    /// most `MAX_OPEN` (64) open at once, else [`Why::Limit`]. A walk reads at
    /// most `MAX_READS` (65 536) types in all, else [`Why::Limit`], so a former
    /// that grows its parameters at each step costs up to that many reads.
    /// Under `NoChoice`, `NoMask` and `Stored` each part first asks its class,
    /// a [`crate::class::class_of`], and is clear at a class that holds no
    /// value in the program.
    /// Under `Objective`, `NoMask` and `Splits` each part asks each fact in
    /// `known` before the rules, and each fact that is a function type is
    /// opened and matched against the part by `says`, with a
    /// [`crate::conv::conv`] for each fit. Every judgment but
    /// `Depth` stops at the first part that is not clear.
    ///
    /// # Mirrors
    ///
    /// `lus_core::walk::Walk::judge`, the walk of `lang.md` 3.6 to 3.8 and 4.8.
    ///
    /// # Called by
    ///
    /// [`crate::depth::reaches`], [`crate::objective::objective`],
    /// [`crate::objective::captured`], [`crate::formation::no_mask`],
    /// [`crate::forms::splits`].
    pub(crate) fn read<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        ty: &Value,
    ) -> Result<bool, Refusal> {
        if self.start.is_none() {
            self.start = Some(cx.depth());
        }
        self.reads = self.reads.saturating_add(1);
        if self.reads > MAX_READS {
            self.endless = true;
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        enter(kernel, Origin::CHECKER)?;
        let found = self.read_type(kernel, cx, ty);
        leave(kernel);
        found
    }

    fn read_type<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        ty: &Value,
    ) -> Result<bool, Refusal> {
        // A proposition is objective by its sort, held as it is or at
        // `ghost`, with no look inside and no fact: a variable of
        // `proposition Type`, a relation of an instance applied, a call that
        // does not reduce of a definition declared to give one (`lang.md`
        // 3.8). What it holds was asked at its declaration (1.3).
        if matches!(self.judgment, Judgment::Objective(..))
            && crate::claims::is_claim(kernel, cx, ty)?
        {
            return Ok(true);
        }
        // A proposition reaches no `Mask`: a proof of it is erased and gives
        // no token, so no bound of it is read (`lang.md` 3.6, rule 4 of 1.3).
        if matches!(self.judgment, Judgment::Depth(..)) && crate::claims::is_claim(kernel, cx, ty)?
        {
            return Ok(true);
        }
        let normal = whnf(kernel, ty)?;
        // No value of a type of class `ghost` or `tracked` is in the program, so
        // it holds no function value there (`lang.md` 2.15): a fact such as
        // `Filled(items)` is not read through.
        if matches!(self.judgment, Judgment::NoChoice)
            && matches!(
                class::class_of(kernel, cx, &normal)?,
                Class4::Zero | Class4::Tracked | Class4::Absent
            )
        {
            return Ok(true);
        }
        // A type of class `ghost` has no value in the program and stores
        // nothing, so it mentions no `Mask` (`lang.md` 4.8). A tuple type is
        // read field by field, each asked on its own, so its class is not
        // asked whole: on a tuple that doubles at each level that would read
        // the same fields again at each.
        if matches!(self.judgment, Judgment::NoMask(_) | Judgment::Stored)
            && !matches!(
                normal.kind(),
                ValueKind::TupleTy(..) | ValueKind::Pi(..) | ValueKind::Array(..)
            )
            && class::class_of(kernel, cx, &normal)? == Class4::Zero
        {
            return Ok(true);
        }
        // A fact in scope decides any part it holds at, the whole type
        // included, before the rules look at it (`lang.md` 3).
        if self.said_here(kernel, cx, ty, &normal)? {
            // A fact reads the terms of the part, which an induction past
            // terms that differ takes to be read by nothing (3.6).
            if self.assumed {
                return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
            }
            self.answered = true;
            return Ok(true);
        }
        // A `match` that does not reduce is clear when each of its branches
        // is.
        if let Some((id, bodies)) = class::waiting_match(kernel, cx, &normal)? {
            let head = Head::Match(id);
            // The first such `match`, where the judgment is what a type
            // mentions: one whose reach does not end, a family that calls
            // itself on other terms for ever, mentions none, and the rest
            // of the type is read with the reads it took given back
            // (`lang.md` 4.8).
            let first = matches!(self.judgment, Judgment::NoMask(_) | Judgment::Stored)
                && !self
                    .reading
                    .iter()
                    .any(|(held, _, _)| matches!(held, Head::Match(_)));
            let reads = self.reads;
            let answer = self.again(kernel, cx, head, normal.clone(), |walk, kernel| {
                for (inner, body) in &bodies {
                    if !walk.read(kernel, inner, body)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            });
            if first && answer.is_err() && self.endless {
                self.endless = false;
                self.reads = reads.saturating_add(1);
                return Ok(true);
            }
            return answer;
        }
        let array = kernel.signature.builtins().global(Known::PreludeArray);
        match normal.kind() {
            ValueKind::Array(elem, _) => self.read(kernel, cx, elem),
            ValueKind::Global(id, spine, ..) if Some(*id) == array => match spine.as_slice() {
                [Elim::App(args)] if args.len() == 2 => self.read(kernel, cx, &args[0]),
                _ => self.open(kernel, cx, ty, &normal),
            },
            ValueKind::Global(id, spine, ..)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                    && kernel.signature.global(*id).map(|decl| decl.kind)
                        == Some(GlobalKind::Extern) =>
            {
                match self.declared(kernel, cx, &normal, *id, spine)? {
                    Some(answer) => Ok(answer),
                    None => self.open(kernel, cx, ty, &normal),
                }
            }
            // A type never exists at runtime: it holds no token, no code
            // and no `Mask` (`lang.md` 1.3, rule 3).
            ValueKind::Sort(..) => Ok(true),
            // A frame mark is a token with no part, of one frame of one
            // thread, and not in the program (`lang.md` 2.10).
            ValueKind::Frame(_) => Ok(matches!(
                self.judgment,
                Judgment::NoCode | Judgment::NoAction | Judgment::NoChoice | Judgment::Depth(_)
            )),
            ValueKind::Pi(telescope, closure, _) => {
                self.function(kernel, cx, &normal, telescope, closure)
            }
            ValueKind::TupleTy(telescope, whole) => {
                Ok(self.fields(kernel, cx, telescope, *whole)?.is_some())
            }
            // A `type` is clear when the type of every field that counts of
            // every constructor is, `Self` counting as one that is.
            ValueKind::TypeCon(id, args, ..) => {
                let store = kernel.store;
                let Some(decl) = kernel.signature.type_con(*id) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                let (whole, ctors) = (decl.class, decl.ctors.clone());
                let count = store.telescope_len(decl.own_params) as usize;
                let arity = count + store.telescope_len(decl.own_indices) as usize;
                let Some(params) = args.get(..count).filter(|_| args.len() == arity) else {
                    return self.open(kernel, cx, ty, &normal);
                };
                let key = Value::new(ValueKind::type_con(*id, params.to_vec().into()));
                // A `type` read to its end already, at the same parameters,
                // reaches nothing it did not reach there (`lang.md` 3.6).
                // Parameters that name a variable the walk opened name
                // another value at each place: they are remembered with each
                // such variable renamed by its place among them, the
                // outermost first, so a reading at parameters that differ
                // only in those variables is the one made there.
                let start = self.start.unwrap_or(cx.depth());
                let opened: Vec<Lvl> = (start.0..cx.depth().0)
                    .map(Lvl)
                    .filter(|level| params.iter().any(|param| matching::mentions(param, *level)))
                    .collect();
                let remembered = match opened.is_empty() {
                    true => key.clone(),
                    false => {
                        let map: BTreeMap<Lvl, Value> = opened
                            .iter()
                            .zip(start.0..)
                            .map(|(level, at)| (*level, Value::var(Lvl(at))))
                            .collect();
                        eval::substitute(kernel, &key, &map)?
                    }
                };
                for (held, of) in &self.read_through {
                    if held == id && conv(kernel, cx.depth(), of, &remembered)? {
                        return Ok(true);
                    }
                }
                let env = Env::new().extend(params);
                let former = *id;
                let kept = remembered;
                let answer = self.again(kernel, cx, Head::Former(*id), key, |walk, kernel| {
                    for ctor in ctors {
                        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.own_fields)
                        else {
                            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                        };
                        let telescope = Telescope::of_term(env.clone(), fields);
                        if walk.fields(kernel, cx, &telescope, whole)?.is_none() {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                })?;
                if answer {
                    self.read_through.push((former, kept));
                }
                Ok(answer)
            }
            _ => self.open(kernel, cx, ty, &normal),
        }
    }

    /// Reads the fields of a telescope that count, each under the fields
    /// before it. It gives the context under every field and the variables
    /// that stand for them, or `None` when a field is not clear.
    fn fields<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        telescope: &Telescope,
        whole: Option<Class>,
    ) -> Result<Option<(Context, Vec<Value>)>, Refusal> {
        let list = binders(kernel, telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(kernel, telescope, binder, &vars)?;
            if self.counts(binder.written, whole) && !self.read(kernel, &inner, &ty)? {
                return Ok(None);
            }
            vars.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Ok(Some((inner, vars)))
    }

    /// Reads what `key`, of head `head`, gives by `read`, unless `key` is
    /// being read already and converts with what it is now, or is a `match`
    /// read already met again on a piece of what it takes apart
    /// ([`on_a_piece`]): then it is `Self`, and adds nothing.
    fn again<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        head: Head,
        key: Value,
        read: impl FnOnce(&mut Self, &mut Kernel<'_, S>) -> Result<bool, Refusal>,
    ) -> Result<bool, Refusal> {
        let mut open = 0;
        for (held_head, held, opened) in &self.reading {
            if *held_head != head {
                continue;
            }
            if !apart(kernel, held, &key)? && conv(kernel, cx.depth(), held, &key)? {
                return Ok(true);
            }
            if matches!(head, Head::Match(_))
                && let Some(past) = on_a_piece(kernel, cx, held, *opened, &key, !self.answered)?
            {
                self.assumed |= past;
                return Ok(true);
            }
            open += 1;
        }
        if open >= MAX_OPEN {
            self.endless = true;
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        self.reading.push((head, key, cx.depth()));
        let answer = read(self, kernel);
        self.reading.pop();
        answer
    }

    // ---- the tables ------------------------------------------------------------------

    /// True when a field written `written`, in a whole whose class is
    /// written `whole`, counts.
    fn counts(&self, written: Written, whole: Option<Class>) -> bool {
        match self.judgment {
            // Every field, the erased ones included: a fact held in a
            // content is part of it (3.8).
            // `NoMask` reads what the walk of 3.6 reads (4.8).
            Judgment::Objective(..)
            | Judgment::Depth(_)
            | Judgment::NoMask(_)
            | Judgment::Stored => true,
            // A field written `ghost` is only mentioned, and holds no token.
            Judgment::Splits(_) => written != Written::Ghost,
            // The fields in the program only.
            Judgment::NoCode | Judgment::NoAction | Judgment::NoChoice => {
                !matches!(written, Written::Ghost | Written::Tracked)
                    && !matches!(whole, Some(Class::Zero | Class::Tracked))
            }
        }
    }

    /// An applied declared type or former, `id` with its arguments `spine`.
    /// `None` where the rules do not decide it.
    fn declared<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        normal: &Value,
        id: GlobalId,
        spine: &[Elim],
    ) -> Result<Option<bool>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(kernel.signature);
        let args = match spine {
            [Elim::App(args)] => args.as_slice(),
            _ => &[],
        };
        let by_class: fn(Class4) -> Option<bool> = match self.judgment {
            // A type the list of 3.8 names is as the list says, `At` among
            // them, and any other is by its class. Held at `ghost`, a declared
            // type of class `tracked` is objective whatever the list says of
            // it (2.5).
            Judgment::Objective(_, held) => {
                if held == Held::AtZero && class::class_of(kernel, cx, normal)? == Class4::Tracked {
                    return Ok(Some(true));
                }
                let named = kernel
                    .signature
                    .builtins()
                    .known_of(id)
                    .and_then(objective::by_name);
                if let Some(answer) = named {
                    return Ok(Some(answer));
                }
                |class| match class {
                    Class4::Many | Class4::Zero => Some(true),
                    Class4::One | Class4::Tracked => Some(false),
                    Class4::Unknown | Class4::Absent | Class4::Once => None,
                }
            }
            // An `Access` to a cell of `U` has a part, and its content is
            // split with it. An `Allocation`, a `Stake`, a `Seen` and a `Shell`
            // have a part; a `Shell` holds no token. Any other
            // declared type of class `tracked` has none, and one of class
            // `free`, `linear` or `ghost` holds no token.
            Judgment::Splits(_) => {
                if Some(id) == builtins.global(Known::MemoryAccess) {
                    return match args.first() {
                        Some(of) => self.read(kernel, cx, of).map(Some),
                        None => Ok(None),
                    };
                }
                let parted = [
                    builtins.global(Known::MemoryAllocation),
                    builtins.global(Known::InvariantStake),
                    builtins.global(Known::AtomicSeen),
                    builtins.global(Known::MemoryShell),
                ];
                if parted.contains(&Some(id)) {
                    return Ok(Some(true));
                }
                |class| match class {
                    Class4::Many | Class4::One | Class4::Zero => Some(true),
                    Class4::Tracked => Some(false),
                    Class4::Unknown | Class4::Absent | Class4::Once => None,
                }
            }
            // A declared type holds no code address.
            Judgment::NoCode | Judgment::NoAction | Judgment::NoChoice => return Ok(Some(true)),
            Judgment::Depth(_) => return self.reached(kernel, cx, id, spine).map(|()| Some(true)),
            // A `Mask` and an `Opened` are what it looks for. An `Invariant` reaches nothing, and the `Give` and
            // the `Get` of a `Trade` are the binder and the result of its
            // step, which are not read. Any other reaches what its
            // parameters that are types reach (4.8, 3.6).
            Judgment::NoMask(_) | Judgment::Stored => {
                // A `Blocking` is of the thread that holds it, as its
                // `Mask` is, and is never stored either (4.2).
                let masks = [
                    builtins.global(Known::InvariantMask),
                    builtins.global(Known::InvariantOpened),
                    builtins.global(Known::EffectsBlocking),
                ];
                if masks.contains(&Some(id)) {
                    return Ok(Some(false));
                }
                if [
                    builtins.global(Known::InvariantInvariant),
                    builtins.global(Known::TradeTrade),
                ]
                .contains(&Some(id))
                {
                    return Ok(Some(true));
                }
                return self.parameters(kernel, cx, id, spine).map(Some);
            }
        };
        Ok(by_class(class::class_of(kernel, cx, normal)?))
    }

    /// What a declared type or former reaches: a `Mask` its bound, a
    /// `Trade` what `Give` and `Get` reach and then its bound, an
    /// `Invariant` nothing. Any other reaches what its parameters that are
    /// types reach, in order.
    fn reached<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        id: GlobalId,
        spine: &[Elim],
    ) -> Result<(), Refusal> {
        let builtins = lus_term::signature::Signature::builtins(kernel.signature);
        match spine {
            _ if Some(id) == builtins.global(Known::InvariantInvariant) => return Ok(()),
            // `.At(b)` reaches `b`. `.Top` is above every level and no `Natural`
            // is, so the `Mask` is an atom of 3.1, and so is one whose bound
            // is not computed: it may be `.Top` (3.6).
            [Elim::App(args)] if Some(id) == builtins.global(Known::InvariantMask) => {
                if let [_, bound] = args.as_slice() {
                    let bound = whnf(kernel, bound)?;
                    match bound.kind() {
                        ValueKind::Ctor(ctor, fields, ..)
                            if Some(*ctor) == builtins.ctor(Known::InvariantBoundAt) =>
                        {
                            if let [level] = fields.as_slice() {
                                self.bounds.push((cx.clone(), level.clone()));
                            }
                        }
                        _ => {
                            let whole = Value::new(ValueKind::Global(
                                id,
                                spine.iter().cloned().collect(),
                                None,
                            ));
                            self.atom(kernel, cx, &whole);
                        }
                    }
                }
                return Ok(());
            }
            [Elim::App(args)] if Some(id) == builtins.global(Known::TradeTrade) => {
                if let [give, get, bound] = args.as_slice() {
                    self.read(kernel, cx, give)?;
                    self.read(kernel, cx, get)?;
                    self.bounds.push((cx.clone(), bound.clone()));
                }
                return Ok(());
            }
            _ => {}
        }
        self.parameters(kernel, cx, id, spine).map(|_| ())
    }

    /// Reads the parameters of the declared former `id` that are types, in
    /// order, given `spine`: true when each is clear.
    fn parameters<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        id: GlobalId,
        spine: &[Elim],
    ) -> Result<bool, Refusal> {
        let Some(decl) = kernel.signature.global(id).copied() else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let mut ty = eval(kernel, &Env::new(), decl.ty)?;
        for elim in spine {
            let normal = whnf(kernel, &ty)?;
            let (Elim::App(args), ValueKind::Pi(telescope, closure, _)) = (elim, normal.kind())
            else {
                break;
            };
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            for (number, (binder, arg)) in list.iter().zip(args).enumerate() {
                let before = args.get(..number).unwrap_or(&[]);
                let param = binder_type(kernel, telescope, binder, before)?;
                if !self.parameter(kernel, cx, &param, arg)? {
                    return Ok(false);
                }
            }
            ty = open(kernel, closure, args, Origin::CHECKER)?;
        }
        Ok(true)
    }

    /// A parameter of a declared former, of type `param`, given `arg`. A
    /// type is read as it is, and a family of types under its binders. A
    /// parameter that is a value reaches nothing. True when it is clear.
    fn parameter<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        param: &Value,
        arg: &Value,
    ) -> Result<bool, Refusal> {
        let normal = whnf(kernel, param)?;
        match normal.kind() {
            ValueKind::Sort(..) => self.read(kernel, cx, arg),
            ValueKind::Pi(telescope, closure, _) => {
                let (inner, vars) = class::open_binders(kernel, cx, telescope)?;
                let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                let member = eval::apply(kernel, arg, vars, Origin::CHECKER)?;
                enter(kernel, Origin::CHECKER)?;
                let done = self.parameter(kernel, &inner, &result, &member);
                leave(kernel);
                done
            }
            _ => Ok(true),
        }
    }

    /// A function type, `normal`.
    fn function<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        normal: &Value,
        telescope: &Telescope,
        closure: &Closure,
    ) -> Result<bool, Refusal> {
        match self.judgment {
            // A function type holds no token, and its binders and its result
            // are where a mask stands (4.8).
            Judgment::Objective(..)
            | Judgment::Splits(_)
            | Judgment::NoMask(_)
            | Judgment::Stored => Ok(true),
            // A function value that runs is a code address; an erased or a
            // tracked one is nothing of the program (2.5).
            Judgment::NoCode => {
                Ok(class::kind_of_function(kernel, cx, normal)? != Some(Kind::Runs))
            }
            // One that runs or is tracked and takes or gives a value used
            // once is an action by its type, whatever value it is.
            Judgment::NoAction => Ok(class::kind_of_function(kernel, cx, normal)?
                == Some(Kind::Erased)
                || !class::takes_or_gives_once_in(kernel, cx, normal)?),
            // One that runs is a code address of one copy of a definition,
            // so it holds a binder chosen at compile time only where its
            // type has one; an erased or a tracked one is never compiled.
            // In a function the checker runs a binder written `constant T` is
            // no key.
            Judgment::NoChoice => {
                let keys = !kernel.signature.runs_in_checker(kernel.global);
                Ok(
                    class::kind_of_function(kernel, cx, normal)? != Some(Kind::Runs)
                        || !chooses(kernel, cx, telescope, keys)?,
                )
            }
            // One that is erased or tracked reaches what the types of its
            // binders and its result reach.
            Judgment::Depth(_) => {
                if class::class_of(kernel, cx, normal)? == Class4::Zero
                    && let Some((inner, vars)) = self.fields(kernel, cx, telescope, None)?
                {
                    let result = open(kernel, closure, &vars, Origin::CHECKER)?;
                    self.read(kernel, &inner, &result)?;
                }
                Ok(true)
            }
        }
    }

    /// Records that `ty` reaches `depth` of itself, an atom of 3.1.
    fn atom<S: Terms>(&mut self, kernel: &Kernel<'_, S>, cx: &Context, ty: &Value) {
        if let Some(depth) = kernel.signature.builtins().global(Known::PreludeDepth) {
            let atom = Elim::App(few![ty.clone()]);
            let atom = Value::new(ValueKind::Global(depth, few![atom], None));
            self.bounds.push((cx.clone(), atom));
        }
    }

    /// True when a fact in scope says the judgment of `ty`, whose weak head
    /// normal form is `normal`: `J(ty)`, or a function type that ends in `J`
    /// at an instance that is `ty`. Only `Objective`, `NoMask` and `Splits`
    /// read facts so.
    fn said_here<S: Terms>(
        &self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        ty: &Value,
        normal: &Value,
    ) -> Result<bool, Refusal> {
        let (known, said): (&[Value], Said<S>) = match self.judgment {
            Judgment::Objective(known, Held::AsIs) => (known, objective::objective_of),
            // Held at `ghost`, a fact `Capturable` says it too (2.5).
            Judgment::Objective(known, Held::AtZero) => (known, objective::captured_of),
            Judgment::NoMask(known) => (known, no_mask_of),
            Judgment::Splits(known) => (known, forms::splits_of),
            _ => return Ok(false),
        };
        for fact in known {
            if says(kernel, cx, fact, said, &[ty, normal])? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What the rules do not decide: a variable, an application of one, a
    /// call that does not reduce. `ty` is the type as it stands and
    /// `normal` its weak head normal form. The facts in scope were asked
    /// of it already, by [`Walk::said_here`].
    fn open<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        cx: &Context,
        ty: &Value,
        normal: &Value,
    ) -> Result<bool, Refusal> {
        match self.judgment {
            Judgment::Objective(..) | Judgment::NoMask(_) => Ok(false),
            // What the walk does not read is not read for a field: a type
            // variable there is checked where the type is applied (4.8).
            Judgment::Stored => Ok(true),
            // A type variable `T: free Type` or `T: ghost Type` holds no token. The
            // token of an allocator has a part, as an `Allocation` has (3.7, 4.7).
            Judgment::Splits(_) => {
                if forms::allocator_token(kernel, cx, normal)?.is_some() {
                    return Ok(true);
                }
                Ok(matches!(normal.kind(), ValueKind::Var(..))
                    && matches!(
                        class::class_of(kernel, cx, normal)?,
                        Class4::Many | Class4::Zero
                    ))
            }
            // A type variable holds no code address.
            Judgment::NoCode | Judgment::NoAction | Judgment::NoChoice => Ok(true),
            // Nothing computes it. A fact that bounds its depth by
            // `depth(Q)` makes it the walk of `Q` here. With no such fact
            // its depth is an atom of 3.1, and so it is where the bound of
            // a fact is no `depth(Q)`.
            Judgment::Depth(known) => {
                for fact in known {
                    let Some(bound) = bound_by(kernel, cx, fact, &[ty, normal])? else {
                        continue;
                    };
                    if let Some(of) = depth_argument(kernel, &bound)? {
                        return self.read(kernel, cx, &of);
                    }
                }
                self.atom(kernel, cx, normal);
                Ok(true)
            }
        }
    }
}

/// True when a binder of `telescope`, under `cx`, is chosen at compile time
/// (`lang.md` 2.15): a key, a `Type` binder, or a binder of a family of types,
/// a function type whose result is a sort, at any number of binders.
/// `keys` says whether a key counts: in a function the checker runs, a
/// binder written `constant T` is no key.
///
/// # Cost
///
/// One [`chosen`] over the telescope, so it reads every binder; it does not stop
/// at the first one chosen.
///
/// # Mirrors
///
/// `lus_core::check::chosen::chosen_in`, the binders chosen at compile time of
/// `lang.md` 2.15.
///
/// # Called by
///
/// [`crate::formation::Walk::function`].
pub(crate) fn chooses<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: &Telescope,
    keys: bool,
) -> Result<bool, Refusal> {
    Ok(!chosen(kernel, cx, telescope, keys)?.is_empty())
}

/// The places of the binders of `telescope`, under `cx`, that are chosen at
/// compile time, as [`chooses`] reads them.
///
/// # Cost
///
/// Linear in the binders of `telescope`: for each, one [`crate::eval::binder_type`]
/// and one push on a cloned context, and one [`crate::eval::whnf`] with an
/// `open_binders` and an `open` per `Pi` in a binder's type, to see whether it is
/// a family of types. It walks no term, only the types of the binders.
///
/// # Mirrors
///
/// `lus_core::check::chosen::chosen_in`, the binders chosen at compile time of
/// `lang.md` 2.15.
///
/// # Called by
///
/// [`crate::formation::chooses`], `crate::typing::written_in_place`.
pub(crate) fn chosen<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: &Telescope,
    keys: bool,
) -> Result<Vec<usize>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut inner = cx.clone();
    let mut vars = Vec::with_capacity(list.len());
    let mut found = Vec::new();
    for (place, binder) in list.iter().enumerate() {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        if (keys && binder.key) || is_family(kernel, &inner, &ty)? {
            found.push(place);
        }
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    Ok(found)
}

/// What LUS2018 says of a key whose type names a binder that runs.
const KEY_TYPE_NAMES_KEYS: &str = "the type of a key names only keys and erased binders: a key \
     is closed where the function is compiled, and so is its type";

/// Refuses a function type of `cx` that runs, `telescope`, where the type of
/// a key names a binder before it that runs and is not chosen at compile
/// time (`lang.md` 2.15): a key is closed where the function is compiled,
/// and so is its type.
///
/// # Cost
///
/// One [`chosen`] of the telescope, one [`class::class_of`] of the type of
/// each binder, and one [`crate::forms::free_indices`] of the type of each
/// key, with one memo shared by all of them.
///
/// # Called by
///
/// `crate::typing::type_of`, at the type of a function that runs.
pub(crate) fn key_types_name_keys<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: lus_term::ids::TelescopeId,
) -> Result<(), Refusal> {
    let binders = Telescope::of_term(cx.env().clone(), telescope);
    let chosen = chosen(kernel, cx, &binders, true)?;
    let Some(list) = kernel.store.telescope(telescope).map(<[_]>::to_vec) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    // The binders that run: of a class in the program, as written or by
    // their type.
    let mut runs = Vec::with_capacity(list.len());
    let mut inner = cx.clone();
    let mut vars = Vec::with_capacity(list.len());
    for binder in &list {
        let ty = binder_type(kernel, &binders, binder, &vars)?;
        let class = class::class_of(kernel, &inner, &ty)?;
        runs.push(match binder.written {
            Written::Ghost => false,
            Written::None => class != Class4::Zero,
            Written::Once | Written::Tracked => true,
        });
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    let mut memo = BTreeMap::new();
    for (at, binder) in list.iter().enumerate() {
        if !binder.key {
            continue;
        }
        let Some(term) = kernel.store.term(binder.ty) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let named = crate::forms::free_indices(kernel, term, &mut memo)?;
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        let names_no_key = named.iter().any(|ix| {
            *ix < at
                && usize::try_from(at - 1 - ix).is_ok_and(|place| {
                    !chosen.contains(&place) && runs.get(place).copied().unwrap_or(true)
                })
        });
        if names_no_key {
            let at = kernel.store.origin(binder.ty).unwrap_or(Origin::CHECKER);
            let error = CheckError::new(at, CheckCode::ChosenOnNoDefinition)
                .with("type", Datum::Term(binder.ty))
                .with("reason", Datum::Text(KEY_TYPE_NAMES_KEYS));
            return Err(kernel.refuse_with(at, Why::Chosen, error));
        }
    }
    Ok(())
}

/// True when `ty` is a sort, or a function type whose result is one: a type
/// of types, or of a family of types.
fn is_family<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    match normal.kind() {
        ValueKind::Sort(..) => Ok(true),
        ValueKind::Pi(telescope, closure, _) => {
            let (inner, vars) = class::open_binders(kernel, cx, telescope)?;
            let result = open(kernel, closure, &vars, Origin::CHECKER)?;
            enter(kernel, Origin::CHECKER)?;
            let found = is_family(kernel, &inner, &result);
            leave(kernel);
            found
        }
        _ => Ok(false),
    }
}

/// True when a value of the type `ty` holds a function type that runs with
/// a binder chosen at compile time, itself or in a field in the program at
/// any depth (`lang.md` 2.15). No value of such a function type is in the
/// program: it is held at `ghost`, or is a key or a field of one.
///
/// # Cost
///
/// One [`Walk::read`] of `ty` with the judgment `NoChoice`, which stops at the
/// first function type that runs with a choice. A type of class `ghost` or
/// `tracked` is not read through, and each `type` it does read asks
/// [`crate::class::class_of`].
///
/// # Mirrors
///
/// `lus_core::check::chosen::holds_chosen`, a value of the type holds a function
/// type with a binder chosen at compile time (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::typing::open_binder`, `crate::typing::gives_no_choice`,
/// `crate::typing::let_body`.
pub(crate) fn holds_choice<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(!Walk::new(Judgment::NoChoice).read(kernel, cx, ty)?)
}

/// What a judgment says of a fact: `X` when the fact is `J(X)`.
type Said<S> = fn(&mut Kernel<'_, S>, &Value) -> Result<Option<Value>, Refusal>;

/// True when the fact of type `fact` says the judgment of `said` of the part
/// of a type that `parts` are forms of, read under `cx` (`lang.md` 3, "The
/// `decided` term"). A fact `J(X)` says it of `X`. A fact that is a function
/// type ending in one says it at an instance: its result is matched against
/// the part, with its parameters as the unknowns, and the instance found
/// has to convert to the part.
fn says<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fact: &Value,
    said: Said<S>,
    parts: &[&Value],
) -> Result<bool, Refusal> {
    let base = cx.depth();
    let mut inner = cx.clone();
    let mut result = fact.clone();
    let of = loop {
        if let Some(of) = said(kernel, &result)? {
            break of;
        }
        let normal = whnf(kernel, &result)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(false);
        };
        let (deeper, vars) = class::open_binders(kernel, &inner, telescope)?;
        result = open(kernel, closure, &vars, Origin::CHECKER)?;
        inner = deeper;
    };
    for part in parts {
        let mut found = BTreeMap::new();
        if !fit(kernel, inner.depth(), base, &of, part, &mut found, true)? {
            continue;
        }
        let instance = eval::substitute(kernel, &of, &found)?;
        if conv(kernel, inner.depth(), &instance, part)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `P` and `e` when `fact` is `NaturalLessOrEqual(depth(P), e)` or `NaturalLess(depth(P), .Successor(e))`.
fn depth_at_most<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fact: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    // `NaturalLessOrEqual` is read at its call, before it unfolds by
    // recursion on its numbers (`lang.md` 1.3).
    let Some((left, bound)) = crate::arith::natural_at_most(kernel, fact)? else {
        return Ok(None);
    };
    let (left, bound) = (&left, &bound);
    if let Some(of) = depth_argument(kernel, left)? {
        return Ok(Some((of, bound.clone())));
    }
    // `NaturalLess(depth(P), .Successor(e))` unfolds to `NaturalLessOrEqual(.Successor(depth(P)), .Successor(e))`,
    // the goal form of a depth: `P` reaches no more than `e` (3.6).
    let (Some(left), Some(bound)) = (succ_of(kernel, left)?, succ_of(kernel, bound)?) else {
        return Ok(None);
    };
    Ok(depth_argument(kernel, &left)?.map(|of| (of, bound)))
}

/// `n` when `value` is `.Successor(n)`, a constructor or a number above zero.
fn succ_of<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<Option<Value>, Refusal> {
    let Some(succ) = kernel
        .signature
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor)
    else {
        return Ok(None);
    };
    let normal = whnf(kernel, value)?;
    Ok(match normal.kind() {
        ValueKind::Ctor(ctor, fields, ..) if *ctor == succ => fields.last().cloned(),
        ValueKind::Nat(number) if *number > BigUint::ZERO => {
            Some(Value::new(ValueKind::Nat(number - BigUint::from(1u32))))
        }
        _ => None,
    })
}

/// `Q` when `bound` is `depth(Q)`.
fn depth_argument<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    bound: &Value,
) -> Result<Option<Value>, Refusal> {
    let Some(depth) = kernel.signature.builtins().global(Known::PreludeDepth) else {
        return Ok(None);
    };
    let normal = whnf(kernel, bound)?;
    Ok(match normal.kind() {
        ValueKind::Global(id, spine, ..) if *id == depth => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// The bound `e` that a fact on a depth, `NaturalLessOrEqual(depth(P), e)` or a function
/// type ending in one, gives the part of a type that `parts` are forms of,
/// read under `cx` (`lang.md` 3.6). Its result is matched against the part
/// with its parameters as the unknowns, as [`says`] matches a fact, and the
/// instance found has to convert to the part. `None` when the fact is of
/// another form or does not cover the part.
///
/// # Cost
///
/// As [`says`]: the parameters of the fact opened once, one `fit` of `P`
/// against each form of the part, and one conversion for each fit; then one
/// substitution of `e`.
///
/// # Mirrors
///
/// `lus_core::check::nosize::depth_bound_by`, the bound a fact on a depth
/// gives a part that nothing computes (`lang.md` 3.6).
///
/// # Called by
///
/// `Walk::open`, for the judgment `depth`.
fn bound_by<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fact: &Value,
    parts: &[&Value],
) -> Result<Option<Value>, Refusal> {
    let base = cx.depth();
    let mut inner = cx.clone();
    let mut result = fact.clone();
    let (of, bound) = loop {
        if let Some(found) = depth_at_most(kernel, &result)? {
            break found;
        }
        let normal = whnf(kernel, &result)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(None);
        };
        let (deeper, vars) = class::open_binders(kernel, &inner, telescope)?;
        result = open(kernel, closure, &vars, Origin::CHECKER)?;
        inner = deeper;
    };
    for part in parts {
        let mut found = BTreeMap::new();
        if !fit(kernel, inner.depth(), base, &of, part, &mut found, true)? {
            continue;
        }
        let instance = eval::substitute(kernel, &of, &found)?;
        if conv(kernel, inner.depth(), &instance, part)? {
            return Ok(Some(eval::substitute(kernel, &bound, &found)?));
        }
    }
    Ok(None)
}

/// Matches `pattern` against `target`: each variable at or above `base`
/// with no spine is an unknown, bound in `found` to what stands at its place
/// in `target`. Two applications of one head are matched argument by
/// argument; where they do not fit, both are computed once (`unfold`) and
/// matched again. Under `depth` variables.
fn fit<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    base: Lvl,
    pattern: &Value,
    target: &Value,
    found: &mut BTreeMap<Lvl, Value>,
    unfold: bool,
) -> Result<bool, Refusal> {
    let pattern = eval::substitute(kernel, pattern, found)?;
    if let ValueKind::Var(lvl, spine) = pattern.kind()
        && spine.is_empty()
        && *lvl >= base
    {
        found.insert(*lvl, target.clone());
        return Ok(true);
    }
    if conv(kernel, depth, &pattern, target)? {
        return Ok(true);
    }
    enter(kernel, Origin::CHECKER)?;
    let fitted = fit_heads(kernel, depth, base, &pattern, target, found);
    leave(kernel);
    if fitted? {
        return Ok(true);
    }
    if !unfold {
        return Ok(false);
    }
    let pattern_normal = whnf(kernel, &pattern)?;
    let target_normal = whnf(kernel, target)?;
    if pattern_normal.address() == pattern.address() && target_normal.address() == target.address()
    {
        return Ok(false);
    }
    fit(
        kernel,
        depth,
        base,
        &pattern_normal,
        &target_normal,
        found,
        false,
    )
}

/// [`fit`] of two values of one head, argument by argument.
fn fit_heads<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    base: Lvl,
    pattern: &Value,
    target: &Value,
    found: &mut BTreeMap<Lvl, Value>,
) -> Result<bool, Refusal> {
    let pairs: Vec<(Value, Value)> = match (pattern.kind(), target.kind()) {
        (ValueKind::Var(left, left_spine), ValueKind::Var(right, right_spine)) if left == right => {
            match spine_pairs(left_spine, right_spine) {
                Some(pairs) => pairs,
                None => return Ok(false),
            }
        }
        (ValueKind::Global(left, left_spine, ..), ValueKind::Global(right, right_spine, ..))
            if left == right =>
        {
            match spine_pairs(left_spine, right_spine) {
                Some(pairs) => pairs,
                None => return Ok(false),
            }
        }
        (ValueKind::TypeCon(left, left_args, ..), ValueKind::TypeCon(right, right_args, ..))
            if left == right && left_args.len() == right_args.len() =>
        {
            left_args
                .iter()
                .cloned()
                .zip(right_args.iter().cloned())
                .collect()
        }
        // An array type, at its element and its length.
        (ValueKind::Array(left, left_len), ValueKind::Array(right, right_len)) => vec![
            (left.clone(), right.clone()),
            (left_len.clone(), right_len.clone()),
        ],
        (ValueKind::Ctor(left, left_args, ..), ValueKind::Ctor(right, right_args, ..))
            if left == right && left_args.len() == right_args.len() =>
        {
            left_args
                .iter()
                .cloned()
                .zip(right_args.iter().cloned())
                .collect()
        }
        _ => return Ok(false),
    };
    for (left, right) in &pairs {
        if !fit(kernel, depth, base, left, right, found, true)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The arguments of two spines of applications and projections, pair by
/// pair; `None` when they differ in shape, project two fields, or hold a
/// `match`. A projection of one field on both sides pairs nothing, so a fact
/// on the former of a record, `function (at: Pointer(U)) -> Objective(A.Owned(at,
/// 1))`, fits that former applied (`lang.md` 3, "The `decided` term").
///
/// # Cost
///
/// Linear in the two spines, one clone per argument.
///
/// # Mirrors
///
/// `lus_core::check::nosize::covers_with`, which matches a fact of the form
/// of a judgment against a part of a type.
///
/// # Called by
///
/// `fit_heads`, for two heads that are one variable or one global.
fn spine_pairs(left: &[Elim], right: &[Elim]) -> Option<Vec<(Value, Value)>> {
    if left.len() != right.len() {
        return None;
    }
    let mut pairs = Vec::new();
    for (left, right) in left.iter().zip(right) {
        match (left, right) {
            (Elim::App(left), Elim::App(right)) if left.len() == right.len() => {
                pairs.extend(left.iter().cloned().zip(right.iter().cloned()));
            }
            (Elim::Proj(left), Elim::Proj(right)) if left == right => {}
            _ => return None,
        }
    }
    Some(pairs)
}

/// `S` when `fact` is `NoMask(S)`.
///
/// # Cost
///
/// One [`crate::eval::whnf`] of `fact`.
///
/// # Mirrors
///
/// `lus_core::depth::no_mask_of`, reading the fact of `lang.md` 4.8 that a
/// type mentions no mask.
///
/// # Called by
///
/// [`crate::formation::Walk::open`], `crate::arith::prove_goal`.
pub fn no_mask_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fact: &Value,
) -> Result<Option<Value>, Refusal> {
    let Some(no_mask) = kernel.signature.builtins().global(Known::PreludeNoMask) else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    Ok(match normal.kind() {
        ValueKind::Global(id, spine, ..) if *id == no_mask => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// True when the type `ty`, under the locals of `cx`, mentions no `Mask` or
/// `Opened` by the judgment of `lang.md` 4.8.
/// `known` are the facts the hole reads, each the type of one: a
/// `NoMask(X)` among them says it of `X`.
///
/// # Cost
///
/// One [`Walk::read`] of `ty` with the judgment `NoMask` and the facts in `known`,
/// which stops at the first `Mask` or `Opened`.
///
/// # Mirrors
///
/// `lus_core::depth::no_mask`, the judgment of `lang.md` 4.8.
///
/// # Called by
///
/// `crate::arith::prove_goal`.
pub fn no_mask<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    Walk::new(Judgment::NoMask(known)).read(kernel, cx, ty)
}

/// Checks that no field of a constructor of the type former `id` stores a
/// `Mask` or an `Opened` (`lang.md` 4.8, LUS4025):
/// each field is read under the parameters and the fields before it.
///
/// # Cost
///
/// For each constructor, one [`crate::eval::binder_type`] and one fresh
/// [`Walk`] with the judgment `Stored` for each field, so one [`Walk::read`] per
/// field, and each walk has its own count of reads. The context is built by
/// pushing one local per field, so the walks share its locals.
///
/// # Mirrors
///
/// `lus_core::depth::stored`, a type that is kept mentions no mask or open
/// invariant (`lang.md` 4.8).
///
/// # Called by
///
/// [`crate::check_rest`], [`crate::check_former`].
pub(crate) fn check_former_stored<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, ctors) = (decl.own_params, decl.ctors.clone());
    let telescope = Telescope::of_term(Env::new(), params);
    let (cx, vars) = class::open_binders(kernel, &Context::new(), &telescope)?;
    let env = Env::new().extend(&vars);
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|data| data.own_fields) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let telescope = Telescope::of_term(env.clone(), fields);
        let list = binders(kernel, &telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut values = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(kernel, &telescope, binder, &values)?;
            let mut walk = Walk::new(Judgment::Stored);
            match walk.read(kernel, &inner, &ty) {
                Ok(true) => {}
                Ok(false) => return Err(kernel.refuse_at(binder.ty, Why::Stored)),
                // A field of a family that calls itself on other terms for
                // ever stores no mask the walk meets: what it stores is asked
                // of each instance where it is given (`lang.md` 4.8).
                Err(_) if walk.endless => {}
                Err(refusal) => return Err(refusal),
            }
            values.push(Value::var(inner.depth()));
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
    }
    Ok(())
}
