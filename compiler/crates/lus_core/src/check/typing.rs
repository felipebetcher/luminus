//! Typing of core terms.
//!
//! Every core term has a type that can be found from the term alone, and this
//! is where that is done. It *finds* a type and never compares two: the
//! elaborator already checked what it built and a later checking layer checks
//! it again, so a pass that only has to know the type of a position — the
//! classes of a call, the type of a field, what a branch learns — asks here and
//! nothing more. The comparisons are few: the hypotheses of a branch, which a
//! pass that enters a branch binds, so it checks that they are the ones the
//! branch owes (`lang.md` 2.6); and the elements of a list, which have to
//! fit its element type (`lang.md` 2.10). The class of a binder at the
//! instance where it stands (`lang.md` 1.3, rule 2) is asked here too, since
//! the passes that count ask it of the same binders.
//!
//! Nothing here changes a term. Writing the type of a `Lam`, of a constructor
//! or of a type former adds new nodes, as quoting does, and the term that was
//! typed is left as it was.
//!
//! Every function counts how deep it has gone, so a term nested past
//! `MAX_DEPTH` answers `CoreError::TooDeep`. A term that cannot be — a call
//! whose callee is no function, a function of no parameter, a field past the
//! end of a tuple, a `match` on a value with no constructors — is
//! `CoreError::Malformed` or `BadId`, and never a panic.

use crate::region::Region;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigUint;

use super::count::held_in;
use crate::class::{self, Class4, class_held_tracked, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::force_at_with;
use crate::eval::{Cx, Unfolding, close_body, eval_at, force_at, open_telescope};
use crate::eval::{apply, project_at, see_through_local};
use crate::index_unify::{Indices, says_nothing, unify_indices_at};
use crate::integer::integer_type_value;
use crate::level::LevelGraph;
use crate::nat;
use crate::quote::{QuoteMode, quote_at};
use crate::value::{Args, Elim, Env, Head, Lazy, Spine, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, Ix, Lvl, Origin, TelescopeId};
use lus_term::ids::{TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{
    Binder, BranchData, FixKind, MatchData, PiClass, Role, SortClass, Term, Written,
};

// ---- the context ------------------------------------------------------------

/// One binder in scope while a term is typed.
#[derive(Clone, Debug)]
struct Entry<'r> {
    /// Its type.
    ty: Value<'r>,
    /// What it is bound to, when a `Let` bound it.
    value: Option<Value<'r>>,
    /// The environment as it was before this binder. Leaving a scope puts it
    /// back, which costs one pointer copy.
    env_before: Env<'r>,
    /// The number of this push, which no other push of any scope takes.
    stamp: u64,
}

/// The number the next binder pushed takes. It only ever goes up, so two
/// binders that stood at one level at two times have two numbers.
static NEXT_STAMP: AtomicU64 = AtomicU64::new(0);

/// A number no binder pushed so far has.
fn next_stamp() -> u64 {
    NEXT_STAMP.fetch_add(1, Ordering::Relaxed)
}

/// The binders a term stands under: for each level, its type as a value, and
/// its definition when a `Let` gave it one. A binder has the class of its
/// type (`lang.md` 1.3, rule 2), so nothing else is kept.
///
/// A binder of a `Lam`, of a `Fix` or of a branch is a variable; a `Let` is
/// transparent, so the environment holds its value and a use of it computes
/// (`lang.md` 2.2).
///
/// # Invariants
///
/// `entries` has one entry per binder, the outermost first, so the binder at
/// level `l` is `entries[l]`. `env` has one value per entry, in the same order,
/// and each entry keeps the environment as it was before its binder, so that
/// [`Locals::truncate`] puts it back with one pointer copy. Every push takes a
/// stamp no other push has taken.
///
/// Cloning a `Locals` copies the vector of entries, linear in the scope; the
/// types and values in it are shared. `crate::check::usage::Walk::branch`
/// clones it once per hypothesis of a branch.
///
/// # Mirrors
///
/// `lus_kernel::typing::Context` checks this again: the locals a term stands
/// under, each with its type and its definition (`lang.md` 1.3).
#[derive(Clone, Debug)]
pub struct Locals<'r> {
    /// Where the environment is made.
    region: &'r Region,
    /// One for each level, the outermost first.
    entries: Vec<Entry<'r>>,
    /// What the binders stand for, which is what a term of this scope is
    /// evaluated in.
    env: Env<'r>,
    /// The types of the binders by level, made when a comparison asks and
    /// dropped when the scope changes.
    types: Option<std::rc::Rc<Vec<Value<'r>>>>,
}

impl<'r> Locals<'r> {
    /// A scope with no binder in it, which is where a closed term stands. Its
    /// environment is made in `region`.
    ///
    /// # Cost
    ///
    /// Constant: nothing is made until a binder is pushed.
    pub fn new(region: &'r Region) -> Locals<'r> {
        Locals {
            region,
            entries: Vec::new(),
            env: Env::empty(),
            types: None,
        }
    }

    /// How many binders are in scope, which is what a caller gives back to
    /// [`Locals::truncate`].
    ///
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no binder is in scope.
    ///
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// How many binders are in scope, as a de Bruijn level: the level the next
    /// binder takes.
    ///
    pub fn depth(&self) -> Lvl {
        Lvl(count(self.entries.len()))
    }

    /// What the binders in scope stand for.
    ///
    pub fn env(&self) -> &Env<'r> {
        &self.env
    }

    /// The type of the binder at a level, or `None` when no binder is there.
    ///
    pub fn ty(&self, level: Lvl) -> Option<&Value<'r>> {
        self.entries.get(level.0 as usize).map(|entry| &entry.ty)
    }

    /// What the binder at a level is bound to, when a `Let` bound it.
    ///
    pub fn definition(&self, level: Lvl) -> Option<&Value<'r>> {
        self.entries.get(level.0 as usize)?.value.as_ref()
    }

    /// The number the binder at a level was pushed with. A binder keeps it
    /// while it stays in scope, a copy of the scope keeps it too, and a
    /// binder pushed later at the same level has another one: what was
    /// worked out from its type is good while the number is the same.
    ///
    pub fn stamp(&self, level: Lvl) -> Option<u64> {
        Some(self.entries.get(level.0 as usize)?.stamp)
    }

    /// Brings a variable into scope and gives its level: a parameter, a field
    /// of a branch, the self name of a local function.
    ///
    /// # Cost
    ///
    /// Constant: it pushes one entry, shares the type and the environment, and
    /// pushes one value on the environment.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::push_binder`,
    /// [`crate::check::typing::enter_branch_at`].
    pub fn push_bound(&mut self, ty: Value<'r>) -> Lvl {
        self.types = None;
        let level = self.depth();
        // The environment keeps the type too: a call through the variable
        // is read by it (rule 6 of `lang.md` 1.3).
        let env = self.env.push_typed(self.region, Value::var(level), ty);
        self.entries.push(Entry {
            ty,
            value: None,
            env_before: self.env,
            stamp: next_stamp(),
        });
        self.env = env;
        level
    }

    /// Brings a transparent binding into scope and gives its level. The
    /// environment holds its value glued to the level, so a use of it
    /// unfolds to that value, and inside a branch that takes it apart to
    /// the constructor of the branch, in every value that read it
    /// (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// Constant: as [`Locals::push_bound`], with the value shared.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::push_binding`, [`push_let`].
    pub fn push_defined(&mut self, ty: Value<'r>, value: Value<'r>) -> Lvl {
        self.types = None;
        let level = self.depth();
        self.entries.push(Entry {
            ty,
            value: Some(value),
            env_before: self.env,
            stamp: next_stamp(),
        });
        let glued = Value::Unfold(
            UnfoldHead::Local(level),
            Spine::new(),
            Lazy::ready(self.region, value),
        );
        self.env = self.env.push(self.region, glued);
        level
    }

    /// Leaves a scope: every binder past `count` goes away, and the environment
    /// is the one that stood before the first of them.
    ///
    /// # Cost
    ///
    /// Linear in the number of binders dropped; the environment is restored in
    /// one pointer copy.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::shrink`, [`leave_branch`], [`type_of_at`].
    pub fn truncate(&mut self, len: usize) {
        if self.entries.len() <= len {
            return;
        }
        self.types = None;
        if let Some(entry) = self.entries.get(len) {
            self.env = entry.env_before;
        }
        self.entries.truncate(len);
    }
}

impl<'r> Locals<'r> {
    /// The types of the binders by level, which conversion reads to know the
    /// type of a variable (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// Linear in the binders the first time after the scope changed, and a
    /// pointer copy after that.
    pub fn scope_types(&mut self) -> std::rc::Rc<Vec<Value<'r>>> {
        if let Some(types) = &self.types {
            return std::rc::Rc::clone(types);
        }
        let types = std::rc::Rc::new(self.entries.iter().map(|entry| entry.ty).collect());
        self.types = Some(std::rc::Rc::clone(&types));
        types
    }
}

// ---- the type of a term -----------------------------------------------------

/// The type of a term, under the binders it stands in.
///
/// It writes the types it has to build into the store, and index unification
/// inside [`enter_branch`] records level edges, which is why it takes the
/// context and the level graph to change.
///
/// # Cost
///
/// One [`type_of_at`] at depth 0: see it.
///
/// # Mirrors
///
/// `lus_kernel::typing::type_of` checks this again: the type of a term under
/// the binders it stands in (`lang.md` 1.3).
pub fn type_of<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
) -> Result<Value<'r>, CoreError> {
    type_of_at(cx, levels, locals, term, 0)
}

/// The same, counting from a depth a caller already reached. A pass that walks
/// a term and asks for types as it goes uses this, so that one count bounds
/// the whole stack.
///
/// # Cost
///
/// Follows the part of the term that gives its type and reads nothing else. A
/// `Var` is one lookup; a `Global` evaluates its declared type once. An `App`
/// types its callee, forces it, evaluates every argument whole with `eval_at`,
/// and closes the result once, so what it costs grows with the size of the
/// arguments and not with their number. A `Let` evaluates its type and its
/// value and then types its body, so a block is walked down its whole chain of
/// bindings on each call. A `Lam` types its body under its binders, quotes the
/// result with [`quote_at`] and writes a new `Pi` into the store, on each call.
/// A `Match` types its scrutinee and evaluates the scrutinee and the motive;
/// its branches are not read. A `Proj` types and evaluates its base. A list, an
/// array or a repeat checks the element type and each item against it, with
/// [`of_type`]. A built-in form of memory is typed by
/// [`crate::check::tokens::form_type`]. Nothing is cached, so the same question
/// asked twice is worked twice. Nesting past [`MAX_DEPTH`] is `TooDeep`.
///
/// # Invariants
///
/// `locals` is left as it was found: a `Let` or a `Lam` pushes binders and
/// takes them back on every path. The store grows by the nodes of the types it
/// writes. `levels` grows by one fresh level for each sort it types.
///
/// # Called by
///
/// [`type_of`], `crate::check::usage::Walk::app`,
/// `crate::check::usage::Walk::match_on`,
/// `crate::check::usage::Walk::moves_tokens`,
/// `crate::check::tokens::At::mend`, `lus_elab::moves::as_value`.
pub fn type_of_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Array(elem, len) => array_type(cx, levels, locals, elem, len, next),
        Term::List(elem, items) => {
            let elem = type_value(cx, levels, locals, elem, next)?;
            for item in cx.store().terms(items).to_vec() {
                of_type(cx, levels, locals, item, &elem, next)?;
            }
            list_of(cx, elem)
        }
        Term::Repeat(elem, item, count) => {
            let elem = type_value(cx, levels, locals, elem, next)?;
            of_type(cx, levels, locals, item, &elem, next)?;
            is_nat(cx, levels, locals, count, next)?;
            list_of(cx, elem)
        }
        // The term written and its value form have one type. The term is only
        // typed: it is erased, and the value form is what runs (`lang.md`
        // 2.15).
        Term::Const(written, value) => {
            let ty = type_of_at(cx, levels, locals, written, next)?;
            form_of_type(cx, levels, locals, value, &ty, next)?;
            Ok(ty)
        }
        Term::Var(ix) => {
            let level = Lvl::of_index(locals.depth(), ix).ok_or(CoreError::BadId)?;
            locals.ty(level).cloned().ok_or(CoreError::BadId)
        }
        // A global is read at the instance its mention writes, and at the
        // levels of its own statement where it writes none (`lang.md` 1.4).
        Term::Global(id, written) => {
            let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
            let at = crate::eval::mention_levels(cx, &Env::empty(), id, written)?;
            let env = crate::eval::levels_env(cx, id, at);
            eval_at(cx, &env, ty, next)
        }
        Term::TypeCon(id, ..) => type_con_type(cx, id, term, next),
        Term::Ctor(id, ..) => ctor_type(cx, id, term, next),
        // No metavariable should reach the core, so one here is a malformed
        // term rather than a term with a type.
        Term::Meta(_) | Term::MetaIn(..) => Err(CoreError::BadId),
        // The level of the sort is inferred by the universe rules
        // (`lang.md` 1.4), so a fresh one is right and cheap here.
        Term::Sort(..) | Term::TupleTy(_, _) | Term::Pi(..) => {
            Ok(Value::Sort(levels.fresh(), SortClass::Any))
        }
        Term::Lam(telescope, body) => lam_type(cx, levels, locals, telescope, body, next),
        Term::App(fun, args) => {
            let callee = type_of_at(cx, levels, locals, fun, next)?;
            let Value::Pi(closure, _) = force_at(cx, callee, next)? else {
                return Err(CoreError::Malformed);
            };
            let terms = cx.store().terms(args).to_vec();
            if cx.store().telescope_len(closure.telescope) as usize != terms.len() {
                return Err(CoreError::Arity);
            }
            let env = *locals.env();
            let mut values = Vec::with_capacity(terms.len());
            for argument in terms {
                values.push(eval_at(cx, &env, argument, next)?);
            }
            close_body(cx, &closure, &values, next)
        }
        Term::Let(id) => {
            let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
            let env = *locals.env();
            let ty = eval_at(cx, &env, data.ty, next)?;
            let here = locals.len();
            let bound = (ty, data.written, data.value);
            let made = push_let(cx, locals, bound, next)
                .and_then(|_| type_of_at(cx, levels, locals, data.body, next));
            locals.truncate(here);
            cx.leave_program(locals.depth());
            made
        }
        // A tuple carries the term of its type, so that its type is read off
        // it and the usage pass finds the class of each field (`lang.md` 2.13).
        Term::Tuple(ty, _) => {
            let env = *locals.env();
            eval_at(cx, &env, ty, next)
        }
        Term::Proj(base, field, _) => {
            let base_type = type_of_at(cx, levels, locals, base, next)?;
            // The type of a field stands on the fields before it, so the base
            // is needed and not only its type.
            let env = *locals.env();
            let value = eval_at(cx, &env, base, next)?;
            // A proof of an `Equal` that computes to a tuple has the fields of
            // the tuple the table writes (`lang.md` 1.5).
            let types = Some(locals.scope_types());
            let row = cx.with_scope_types(types, locals.depth(), |cx| {
                equality_row(cx, locals.depth(), &base_type, next)
            })?;
            let (_, ty) =
                field_type_at(cx, &value, row.as_ref().unwrap_or(&base_type), field, next)?;
            // A field of a proof is read only where its type is a claim: which
            // proof shows a claim is no data (rule 4 of `lang.md` 1.3).
            let depth = locals.depth();
            let lookup = |level: Lvl| locals.ty(level).cloned();
            let seen = crate::class::Locals::Lookup(depth, &lookup);
            if crate::class::is_claim(cx, seen, &base_type)?
                && !crate::class::is_claim(cx, seen, &ty)?
            {
                return Err(CoreError::Malformed);
            }
            Ok(ty)
        }
        Term::Match(id) => {
            let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee_ty = type_of_at(cx, levels, locals, data.scrutinee, next)?;
            check_scrutinee(cx, &data, &scrutinee_ty, next)?;
            if let Some(place) = data.place {
                let scrutinee = (data.scrutinee, &scrutinee_ty);
                if !super::tokens::place_fits(cx, levels, locals, place, scrutinee, next)? {
                    return Err(CoreError::Malformed);
                }
            }
            proof_type(cx, levels, locals, &data, &scrutinee_ty, next)?;
            respects_type(cx, levels, locals, &data, &scrutinee_ty, next)?;
            let env = *locals.env();
            let scrutinee = eval_at(cx, &env, data.scrutinee, next)?;
            let whole = eval_at(cx, &env.push(cx.region(), scrutinee), data.motive, next)?;
            if !gives_no_data(cx, locals, &data, &whole)? {
                return Err(CoreError::Malformed);
            }
            Ok(whole)
        }
        Term::Fix(id) => {
            let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
            let env = *locals.env();
            // A `loop` of no state is called where it is written
            // (`lang.md` 2.14), so it is a value of its result type. A local
            // function of no parameter is a function like any other, called
            // with `()` (`lang.md` 2.3).
            if data.kind == FixKind::Loop && cx.store().telescope_len(data.telescope) == 0 {
                return eval_at(cx, &env, data.result, next);
            }
            let pi = cx.store_mut().add(
                Term::Pi(data.telescope, data.result, PiClass::Computed),
                Origin::CHECKER,
            );
            eval_at(cx, &env, pi, next)
        }
        // A `Natural` literal has the type the checker knows by name (`lang.md`
        // 2.11). A builtin the signature never got is a declaration the core
        // does not hold, which is `BadId`.
        Term::Nat(_) => {
            let id = cx
                .signature()
                .builtins()
                .type_con(Known::PreludeNatural)
                .ok_or(CoreError::BadId)?;
            Ok(crate::make::type_con_value(
                cx,
                id,
                cx.region().run(Vec::new()),
            ))
        }
        // A literal of an integer type carries it: `FixedInteger` of
        // `fixed_integers.lus` at the two constructors of its keys.
        Term::Integer(ty, _) => integer_type_value(cx, ty, next),
        // A string literal is the address of its bytes, a `Pointer(Text)`
        // (`lang.md` 2.11).
        Term::Str(_) => {
            let id = cx
                .signature()
                .builtins()
                .global(Known::EffectsText)
                .ok_or(CoreError::BadId)?;
            let text = global_type(cx, id, next)?;
            super::tokens::ref_of(cx, text, next)
        }
        // A decided hole has the type it says it proves. The goal is closed,
        // so it is read in no environment (`lang.md` 3).
        Term::Decided(id) => {
            let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
            eval_at(cx, &Env::empty(), data.goal, next)
        }
        // `cast(A, B, e, x)`: `A` and `B` types of one sort, `e` a proof of
        // `Equal(A, B)` at it, `x` of `A`; the cast is of `B` (`lang.md` 1.5).
        Term::Cast(parts) => {
            let data = cx.store().cast(parts).ok_or(CoreError::BadId)?;
            let sort = type_of_at(cx, levels, locals, data.from, next)?;
            let sort = force_at(cx, sort, next)?;
            if !matches!(sort, Value::Sort(..)) {
                return Err(CoreError::Malformed);
            }
            let env = *locals.env();
            let from = eval_at(cx, &env, data.from, next)?;
            let to = type_value(cx, levels, locals, data.to, next)?;
            let eq = cx
                .signature()
                .builtins()
                .type_con(Known::PreludeEqual)
                .ok_or(CoreError::BadId)?;
            let args = cx.region().run(vec![sort, from, to]);
            of_type(
                cx,
                levels,
                locals,
                data.eq,
                &crate::make::type_con_value(cx, eq, args),
                next,
            )?;
            of_type(cx, levels, locals, data.value, &from, next)?;
            Ok(to)
        }
        // `ap(F, a, b, e)`: `F` a function of one binder `x: T` whose result
        // is a sort `S`, `a` and `b` of `T`, `e` a proof of `Equal(T, a, b)`;
        // the `ap` proves `Equal(S, F(a), F(b))`, at no level of its own
        // (`lang.md` 1.5).
        Term::Ap(parts) => {
            let data = cx.store().ap(parts).ok_or(CoreError::BadId)?;
            let family_type = type_of_at(cx, levels, locals, data.family, next)?;
            let Value::Pi(closure, _) = force_at(cx, family_type, next)? else {
                return Err(CoreError::Malformed);
            };
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?;
            let [binder] = binders else {
                return Err(CoreError::Malformed);
            };
            let index = eval_at(cx, &closure.env, binder.ty, next)?;
            let fresh = Value::var(locals.depth());
            let sort = close_body(cx, &closure, &[fresh], next)?;
            let sort = force_at(cx, sort, next)?;
            if !matches!(sort, Value::Sort(..)) {
                return Err(CoreError::Malformed);
            }
            of_type(cx, levels, locals, data.left, &index, next)?;
            of_type(cx, levels, locals, data.right, &index, next)?;
            let env = *locals.env();
            let family = eval_at(cx, &env, data.family, next)?;
            let left = eval_at(cx, &env, data.left, next)?;
            let right = eval_at(cx, &env, data.right, next)?;
            let eq = cx
                .signature()
                .builtins()
                .type_con(Known::PreludeEqual)
                .ok_or(CoreError::BadId)?;
            let between = cx.region().run(vec![index, left, right]);
            of_type(
                cx,
                levels,
                locals,
                data.eq,
                &crate::make::type_con_value(cx, eq, between),
                next,
            )?;
            let one = apply(cx, family, cx.region().run([left]))?;
            let other = apply(cx, family, cx.region().run([right]))?;
            Ok(crate::make::type_con_value(
                cx,
                eq,
                cx.region().run(vec![sort, one, other]),
            ))
        }
        // A built-in form of memory that is refused where it stands has no
        // type: the pass that counts says why (`check::usage`).
        Term::Form(id) => {
            let form = cx.store().form(id).ok_or(CoreError::BadId)?;
            if let lus_term::term::Form::Sized(list, proof) = form {
                return sized_type(cx, levels, locals, list, proof, next);
            }
            super::tokens::form_type(cx, levels, locals, form, next)?
                .map_err(|_| CoreError::Malformed)
        }
    }
}

/// Whether a `match` takes no data out of a proof (rule 4 of `lang.md`
/// 1.3): its scrutinee is no proof, or no constructor fits, or the claim is
/// taken apart wherever any value is expected, or the `match` gives a
/// claim.
///
/// # Cost
///
/// Constant where the scrutinee is no proof; otherwise one
/// [`crate::class::taken_apart_anywhere`] and one
/// [`crate::class::is_claim`] of the type of the whole.
fn gives_no_data<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    data: &MatchData,
    whole: &Value<'r>,
) -> Result<bool, CoreError> {
    let Some(type_con) = data.type_con else {
        return Ok(true);
    };
    if !cx
        .signature()
        .type_con(type_con)
        .ok_or(CoreError::BadId)?
        .claim
    {
        return Ok(true);
    }
    if cx.store().branches(data.branches).is_empty() && data.default.is_none() {
        return Ok(true);
    }
    if crate::class::taken_apart_anywhere(cx, type_con)? {
        return Ok(true);
    }
    let depth = locals.depth();
    let lookup = |level: Lvl| locals.ty(level).cloned();
    let seen = crate::class::Locals::Lookup(depth, &lookup);
    crate::class::is_claim(cx, seen, whole)
}

/// The type a `match` holds of its scrutinee, against the one the
/// scrutinee has: held where that type is a claim, and may be where its
/// type has one constructor with no field, and then the same type
/// (`lang.md` 1.5, 2.3).
///
/// # Cost
///
/// One [`crate::class::is_claim`] of the scrutinee's type, and where the
/// type is held, its evaluation and one comparison.
fn proof_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    data: &MatchData,
    scrutinee_ty: &Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    let depth = locals.depth();
    let lookup = |level: Lvl| locals.ty(level).cloned();
    let seen = crate::class::Locals::Lookup(depth, &lookup);
    let claim = crate::class::is_claim(cx, seen, scrutinee_ty)?;
    let fieldless = match data.type_con {
        Some(id) => one_fieldless(cx, id)?,
        None => false,
    };
    match (data.of, claim || fieldless) {
        (None, _) if !claim => Ok(()),
        (Some(of), true) => {
            let held = eval_at(cx, locals.env(), of, rec)?;
            match same(cx, levels, depth, &held, scrutinee_ty, rec)? {
                true => Ok(()),
                false => Err(CoreError::Malformed),
            }
        }
        _ => Err(CoreError::Malformed),
    }
}

/// Whether the former `id` has one constructor, and it has no field.
fn one_fieldless(cx: &Cx<'_>, id: TypeConId) -> Result<bool, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let [only] = decl.ctors.as_slice() else {
        return Ok(false);
    };
    let made = cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
    Ok(cx.store().telescope_len(made.own_fields) == 0)
}

/// A `match` on a quotient holds the proof that its one branch gives one
/// value for two related values, where its type is no claim, and its type
/// is one at every class (`lang.md` 2.6). Any other `match` holds none.
fn respects_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    data: &MatchData,
    scrutinee_ty: &Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    let quotient = data
        .type_con
        .is_some_and(|id| crate::quotient::is_quotient(cx.signature(), id));
    if !quotient {
        return match data.respects {
            None => Ok(()),
            Some(_) => Err(CoreError::Malformed),
        };
    }
    let Value::TypeCon(_, args, ..) = force_at(cx, *scrutinee_ty, rec)? else {
        return Err(CoreError::Malformed);
    };
    let [carrier, related, objective] = args.as_slice() else {
        return Err(CoreError::Malformed);
    };
    let branches = cx.store().branches(data.branches).to_vec();
    let [branch] = branches.as_slice() else {
        return Err(CoreError::Malformed);
    };
    if data.default.is_some() {
        return Err(CoreError::Malformed);
    }
    let env = *locals.env();
    let hypotheses = cx.store().telescope_len(branch.hypotheses);
    let owed = crate::quotient::obligation(
        cx,
        levels,
        locals.depth(),
        &env,
        (carrier, related, objective),
        (data.motive, branch.body, hypotheses),
        [lus_term::ids::Name(0); 3],
    )?;
    match owed {
        crate::quotient::Obligation::None => Ok(()),
        crate::quotient::Obligation::Owes(goal) => {
            let Some(proof) = data.respects else {
                return Err(CoreError::Malformed);
            };
            let found = type_of_at(cx, levels, locals, proof, rec)?;
            match same(cx, levels, locals.depth(), &found, &goal, rec)? {
                true => Ok(()),
                false => Err(CoreError::Malformed),
            }
        }
    }
}

/// The type of a list given for an array with the proof of its length
/// (`lang.md` 2.10): `Array(T, n)`, where the list is a `List(Content(T))`
/// and the proof an `Equal(length(list), n)`.
fn sized_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    list: TermId,
    proof: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(list_id), Some(content), Some(eq), Some(length)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeLength),
    ) else {
        return Err(CoreError::Malformed);
    };
    // An array in an erased position is the list of the contents of its
    // cells, so it is such a list here too.
    let found = type_of_at(cx, levels, locals, list, rec)?;
    let (cell, elem) = match force_at(cx, found, rec)? {
        Value::TypeCon(id, args, ..) if id == list_id => {
            let [cell] = args.as_ref() else {
                return Err(CoreError::Malformed);
            };
            let Value::TypeCon(held, inner, ..) = force_at(cx, *cell, rec)? else {
                return Err(CoreError::Malformed);
            };
            let ([elem], true) = (inner.as_ref(), held == content) else {
                return Err(CoreError::Malformed);
            };
            (*cell, *elem)
        }
        Value::Array(parts) => (
            crate::make::type_con_value(cx, content, cx.region().run(vec![parts.0])),
            parts.0,
        ),
        _ => return Err(CoreError::Malformed),
    };
    let stated = type_of_at(cx, levels, locals, proof, rec)?;
    let Value::TypeCon(id, sides, ..) = force_at(cx, stated, rec)? else {
        return Err(CoreError::Malformed);
    };
    let ([_, long, count], true) = (sides.as_ref(), id == eq) else {
        return Err(CoreError::Malformed);
    };
    let env = *locals.env();
    let items = eval_at(cx, &env, list, rec)?;
    let head = crate::make::global_value(cx, length)?;
    let measured = apply(cx, head, cx.region().run([cell, items]))?;
    if !same(cx, levels, locals.depth(), &measured, long, rec)? {
        return Err(CoreError::Malformed);
    }
    Ok(Value::Array(cx.region().alloc((elem, *count))))
}

/// Brings a binding into scope, with its value as its definition. A binding
/// whose value is a call that is no term has none: its name is a new value
/// that only its type speaks of, and nothing unfolds it (`lang.md` 2.7 and
/// rule 6 of 1.3). The value is a term under the binders of `locals`.
///
/// # Cost
///
/// One [`crate::check::action::binds_a_new_value`] walk of `value`, which
/// reads a block, a branch, a tuple or the arguments of a constructor at any
/// depth and evaluates each value it passes. Then either one [`class_at`] of
/// the type, or one `eval_at` of the whole value, and one push.
///
/// # Called by
///
/// [`type_of_at`].
pub fn push_let<'r>(
    cx: &mut Cx<'r>,
    locals: &mut Locals<'r>,
    (ty, written, value): (Value<'r>, Written, TermId),
    rec: u32,
) -> Result<Lvl, CoreError> {
    if super::action::binds_a_new_value(cx, locals, value, rec)? {
        // What it names is in the program unless the binding holds it out
        // of it, and then a function it holds is not known (`lang.md` 2.15).
        let held = class_at(cx, locals, written, &ty)?;
        let level = locals.push_bound(ty);
        if held.in_program() {
            cx.hold_in_program(level);
        }
        return Ok(level);
    }
    let env = *locals.env();
    let value = eval_at(cx, &env, value, rec)?;
    Ok(locals.push_defined(ty, value))
}

/// The value of a global that a builtin names: the type of a `u64` or of a
/// string literal. It is what evaluating that name would give, so a declared
/// type former is stuck and a definition is glued to its body.
fn global_type<'r>(cx: &mut Cx<'r>, id: GlobalId, rec: u32) -> Result<Value<'r>, CoreError> {
    let global = crate::make::add_global(cx, id, Origin::CHECKER);
    eval_at(cx, &Env::empty(), global, rec)
}

/// The type of a function: the `Pi` of its telescope and the type of its body.
///
/// A `Lam` of no binder is `function () { body }`, a function of no
/// parameter (`lang.md` 2.3): its type is the `Pi` of no binder over the type
/// of its body, and a call with no argument runs the body.
fn lam_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    telescope: TelescopeId,
    body: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let outer = *locals.env();
    let here = locals.len();
    let made = lam_result(cx, levels, locals, telescope, body, rec);
    locals.truncate(here);
    cx.leave_program(locals.depth());
    let result = made?;
    let pi = cx.store_mut().add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    eval_at(cx, &outer, pi, rec)
}

/// The type of the body of a function, written out under its binders so that
/// it can stand as the result of a `Pi`.
fn lam_result<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    telescope: TelescopeId,
    body: TermId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for binder in &binders {
        let env = *locals.env();
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        // A binder declared `linear` or `free` that is no key is a variable of the
        // program: a function it holds is not known (`lang.md` 2.15).
        let held = class_at(cx, locals, binder.written, &ty)?;
        let level = locals.push_bound(ty);
        if held.in_program() && !binder.key {
            cx.hold_in_program(level);
        }
    }
    let result = type_of_at(cx, levels, locals, body, rec)?;
    let depth = locals.depth();
    quote_at(cx, depth, &result, QuoteMode::Folded, rec)
}

/// The type of an inductive type former: a `Pi` over its parameters and then
/// its indices, to `Type` at its level, at the levels of the mention `at`.
fn type_con_type<'r>(
    cx: &mut Cx<'r>,
    id: TypeConId,
    at: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let (params, indices, level) = {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        (decl.own_params, decl.own_indices, decl.own_level)
    };
    let mut binders = cx
        .store()
        .telescope(params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    binders.extend_from_slice(cx.store().telescope(indices).ok_or(CoreError::BadId)?);
    let sort = cx
        .store_mut()
        .add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let ty = if binders.is_empty() {
        sort
    } else {
        let telescope = cx.store_mut().add_telescope(&binders);
        cx.store_mut().add(
            Term::Pi(telescope, sort, PiClass::Computed),
            Origin::CHECKER,
        )
    };
    let ty = at_former(cx, id, ty, at)?;
    eval_at(cx, &Env::empty(), ty, rec)
}

/// `ty`, a type the declaration of the former `id` states, at the levels
/// of the mention `at` of it or of one of its constructors: the instance it
/// writes, and the levels of its own statement where it writes none
/// (`lang.md` 1.4).
///
/// # Cost
///
/// Nothing for an empty instance; otherwise one walk of `ty` with a new
/// node for each node above a renamed sort.
fn at_former<'r>(
    cx: &mut Cx<'r>,
    id: TypeConId,
    ty: TermId,
    at: TermId,
) -> Result<TermId, CoreError> {
    let Some(scheme) = cx.signature().former_scheme(id).cloned() else {
        return Ok(ty);
    };
    let written = match cx.store().term(at) {
        Some(Term::TypeCon(_, written) | Term::Ctor(_, written)) => written,
        _ => lus_term::term::Range::empty(),
    };
    let written = crate::eval::former_levels(cx, &Env::empty(), id, written)?;
    if written.is_empty() {
        return Ok(ty);
    }
    let renamed = crate::instance::written_mention(&scheme, written.as_slice());
    crate::instance::rename_mention(cx, ty, &renamed, &scheme)
}

/// The type of a constructor: a `Pi` over the parameters of its type, erased
/// and implicit, then its fields, to the type applied to the parameters and
/// the result indices (`lang.md` 2.4), at the levels of the mention `at`.
fn ctor_type<'r>(
    cx: &mut Cx<'r>,
    id: CtorId,
    at: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let decl = *cx.signature().ctor(id).ok_or(CoreError::BadId)?;
    let params_id = cx
        .signature()
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?
        .own_params;
    let params = cx
        .store()
        .telescope(params_id)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let fields = cx
        .store()
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let indices = cx.store().terms(decl.own_result_indices).to_vec();
    // The result stands under the parameters and then the fields, and the
    // indices the constructor declares are written there already.
    let under = count(params.len()).saturating_add(count(fields.len()));
    // The result is the former at the levels of the mention: its own
    // levels here, which the reading at the mention renames.
    let own: Vec<lus_term::ids::LevelId> = cx
        .signature()
        .former_scheme(decl.type_con)
        .map(|scheme| scheme.own.clone())
        .unwrap_or_default();
    let sorts: Vec<TermId> = own
        .iter()
        .map(|&level| {
            cx.store_mut()
                .add(Term::Sort(level, SortClass::Any), Origin::CHECKER)
        })
        .collect();
    let instance = cx.store_mut().add_terms(&sorts);
    let head = cx
        .store_mut()
        .add(Term::TypeCon(decl.type_con, instance), Origin::CHECKER);
    let mut args = Vec::with_capacity(params.len().saturating_add(indices.len()));
    for at in 0..count(params.len()) {
        let ix = under.saturating_sub(1).saturating_sub(at);
        args.push(cx.store_mut().add(Term::Var(Ix(ix)), Origin::CHECKER));
    }
    args.extend(indices);
    let result = if args.is_empty() {
        head
    } else {
        let range = cx.store_mut().add_terms(&args);
        cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
    };
    if under == 0 {
        return eval_at(cx, &Env::empty(), result, rec);
    }
    let mut binders: Vec<Binder> = params
        .iter()
        .map(|binder| Binder {
            written: Written::Ghost,
            implicit: true,
            role: Role::Implicit,
            ..*binder
        })
        .collect();
    binders.extend(fields);
    let telescope = cx.store_mut().add_telescope(&binders);
    let pi = cx.store_mut().add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    let pi = at_former(cx, decl.type_con, pi, at)?;
    eval_at(cx, &Env::empty(), pi, rec)
}

/// What a `match` takes apart is a value of the inductive type it names, or of
/// a tuple type when it names none (`lang.md` 2.6 and 2.13). It gives that
/// type forced,
/// which is what a branch then reads, so that typing the `match` and going
/// into one of its branches ask the one question.
fn check_scrutinee<'r>(
    cx: &Cx<'r>,
    data: &MatchData,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let forced = force_at(cx, *ty, rec)?;
    match &forced {
        Value::TypeCon(found, ..) if data.type_con == Some(*found) => Ok(forced),
        Value::TupleTy(_, _) if data.type_con.is_none() => Ok(forced),
        _ => Err(CoreError::Malformed),
    }
}

// ---- memory -----------------------------------------------------------------

/// The value of a term that has to be a type: its own type is a sort.
fn type_value<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    ty: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let sort = type_of_at(cx, levels, locals, ty, rec)?;
    if !matches!(force_at(cx, sort, rec)?, Value::Sort(..)) {
        return Err(CoreError::Malformed);
    }
    let env = *locals.env();
    eval_at(cx, &env, ty, rec)
}

/// The class of a type that stands under the binders of `locals`, with a
/// class that is not known kept apart from `linear`.
fn class4_at<'r>(cx: &Cx<'r>, locals: &Locals<'r>, ty: &Value<'r>) -> Result<Class4, CoreError> {
    let depth = locals.depth();
    let lookup = |level: Lvl| locals.ty(level).cloned();
    class_of(cx, class::Locals::Lookup(depth, &lookup), ty)
}

/// Checks the value form of a `constant` against the type of its term. An
/// array literal is read by its items, each at the element type: the length
/// of the literal, and those inside it, are the lengths of the value the
/// term computes, and the term holds the proof that they fit where only
/// 3.1 decides it (`lang.md` 2.15, 3.4). Strict evaluation ties the two.
fn form_of_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    form: TermId,
    ty: &Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    let mut todo = vec![(form, *ty)];
    while let Some((at, ty)) = todo.pop() {
        let Some(Term::List(_, items)) = cx.store().term(at) else {
            of_type(cx, levels, locals, at, &ty, rec)?;
            continue;
        };
        match force_at(cx, ty, rec)? {
            Value::Array(parts) => {
                let elem = &parts.0;
                todo.extend(cx.store().terms(items).iter().map(|&item| (item, *elem)));
            }
            _ => of_type(cx, levels, locals, at, &ty, rec)?,
        }
    }
    Ok(())
}

/// Checks that a term has the type `expected`, by conversion: a list
/// literal fits an array of its length (`lang.md` 2.10).
///
/// # Cost
///
/// For a list or a repeat written against an array type, one [`of_type`] per
/// item and one conversion of the length. Otherwise one [`type_of_at`] of the
/// term and up to three conversions of the type it found against `expected`:
/// the type itself, as the content of an array (which asks [`has_length`]), and
/// as an array standing for its content. Each conversion is one [`convert_at`]
/// of the two types.
///
/// # Invariants
///
/// Never solves a meta; the conversions run with nothing to solve.
///
/// # Called by
///
/// [`type_of_at`], `crate::check::tokens::At::closed_value`,
/// `lus_elab::function::is_const_of_type`.
pub(crate) fn of_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    expected: &Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    if let Some(fits) = array_literal(cx, levels, locals, term, expected, rec)? {
        return if fits {
            Ok(())
        } else {
            Err(CoreError::Malformed)
        };
    }
    let found = type_of_at(cx, levels, locals, term, rec)?;
    let depth = locals.depth();
    // Conversion reads the types of these locals.
    let types = Some(locals.scope_types());
    let fits = cx.with_scope_types(types, depth, |cx| {
        same(cx, levels, depth, &found, expected, rec)
    })? || is_content_of_array(cx, levels, locals, term, &found, expected, rec)?
        || is_array_as_content(cx, levels, depth, &found, expected, rec)?;
    if fits {
        Ok(())
    } else {
        Err(CoreError::Malformed)
    }
}

/// Whether a term of type `found` is the content of an array of type
/// `expected`: an erased value of `Array(T, n)` is the list of the contents
/// of its cells, a `List(Content(T))` of length `n` (`lang.md` 2.10), so
/// the list stands for the array when its length is decided equal to `n`.
/// Such a list is of class `ghost`, so it stands for an array in no position
/// that runs.
fn is_content_of_array<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let Value::Array(parts) = force_at(cx, *expected, rec)? else {
        return Ok(false);
    };
    let builtins = *cx.signature().builtins();
    let (Some(list), Some(content)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(false);
    };
    let depth = locals.depth();
    let cell = crate::make::type_con_value(cx, content, cx.region().run(vec![parts.0]));
    let cells = crate::make::type_con_value(cx, list, cx.region().run(vec![cell]));
    if !same(cx, levels, depth, found, &cells, rec)? {
        return Ok(false);
    }
    let env = *locals.env();
    let value = eval_at(cx, &env, term, rec)?;
    has_length(cx, levels, locals, &value, &cell, &parts.1, rec)
}

/// Whether a list of items of type `item` is decided to have `count` items
/// (`lang.md` 2.10): its length as [`content_length`] reads it converts
/// with `count`, or a local in scope is an `Equal` between the two; and so for
/// `length` of the list as it stands, which is what a proof in scope is
/// most often about.
///
/// # Cost
///
/// Up to two decided equalities, each one conversion and then a scan of every
/// binder in scope: it forces the type of each, and for each `Equal` among them it
/// converts up to four times. Before the first it reads the list with
/// [`content_length`].
///
/// # Called by
///
/// [`of_type`], `lus_elab::memory::has_the_length`.
pub fn has_length<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    list: &Value<'r>,
    item: &Value<'r>,
    len: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if let Some(read) = content_length(cx, levels, locals, list, item, rec)?
        && decided_equal(cx, levels, locals, &read, len, rec)?
    {
        return Ok(true);
    }
    let Some(length) = cx.signature().builtins().global(Known::PreludeLength) else {
        return Ok(false);
    };
    let length = crate::make::global_value(cx, length)?;
    let plain = apply(cx, length, cx.region().run([*item, *list]))?;
    decided_equal(cx, levels, locals, &plain, len, rec)
}

/// The length of a list, read through what builds it, by the equations of
/// the prelude for each (`lang.md` 2.10): `.Nil` and `.Prepend`, `[e; k]`,
/// `append`, `take`, `drop`, `update`, `set_nth` and `contents`, and a term
/// of type `Array(T, m)`, whose content has `m` items. `take` and `drop`
/// truncate, as `truncated_difference` does. Anything else is `length` of it. `None` in a
/// library that lacks the function of the prelude a reading needs.
///
/// # Cost
///
/// Walks the written `.Prepend` cells of the list, forcing each tail once, then
/// reads what the list ends in by the equations of the prelude: one recursive
/// call for `append` (two), `take`, `drop`, `update`, `set_nth` and `contents`.
/// A term that none of those names is quoted whole with [`quote_at`] and typed
/// with [`type_of_at`] to read the length of an array. So it is linear in the
/// cells written and the builders nested, plus one quote and one typing of the
/// last list it cannot read.
///
/// # Called by
///
/// [`has_length`], `lus_elab::memory::has_the_length`.
pub fn content_length<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    list: &Value<'r>,
    item: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let builtins = *cx.signature().builtins();
    let call = |cx: &mut Cx<'r>, global: Option<GlobalId>, args: Vec<Value<'r>>| {
        let Some(global) = global else {
            return Ok(None);
        };
        let head = crate::make::global_value(cx, global)?;
        apply(cx, head, cx.region().run(args)).map(Some)
    };
    // The items written out, counted down to what they end in.
    let mut written = 0u32;
    let mut rest = force_at_with(cx, *list, rec, Unfolding::No)?;
    loop {
        let tail = match &rest {
            Value::Ctor(id, fields, ..)
                if Some(*id) == builtins.ctor(Known::PreludeListPrepend) =>
            {
                fields.last().cloned()
            }
            _ => None,
        };
        let Some(tail) = tail else {
            break;
        };
        written = written.checked_add(1).ok_or(CoreError::TooDeep)?;
        rest = force_at_with(cx, tail, rec, Unfolding::No)?;
    }
    let of_rest = 'read: {
        if matches!(&rest, Value::Ctor(id, ..) if Some(*id) == builtins.ctor(Known::PreludeListNil))
        {
            break 'read Some(Value::Nat(cx.region().nat(BigUint::ZERO)));
        }
        let args_of = |global: Option<GlobalId>| global.and_then(|id| call_args(&rest, id));
        if let Some(args) = args_of(builtins.global(Known::PreludeReplicate))
            && let [_, count, _] = args.as_ref()
        {
            break 'read Some(*count);
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeAppend))
            && let [of, left, right] = args.as_ref()
        {
            let left = content_length(cx, levels, locals, left, of, next)?;
            let right = content_length(cx, levels, locals, right, of, next)?;
            let (Some(left), Some(right)) = (left, right) else {
                return Ok(None);
            };
            break 'read call(
                cx,
                builtins.global(Known::PreludeNaturalSum),
                vec![left, right],
            )?;
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeTake))
            && let [of, count, items] = args.as_ref()
        {
            // The lesser of the two, as `lang.md` 2.10 writes it:
            // `truncated_difference(length(c), truncated_difference(length(c), n))`.
            let all = content_length(cx, levels, locals, items, of, next)?;
            let Some(all) = all else {
                return Ok(None);
            };
            let Some(left) = call(
                cx,
                builtins.global(Known::PreludeTruncatedDifference),
                vec![all, *count],
            )?
            else {
                return Ok(None);
            };
            break 'read call(
                cx,
                builtins.global(Known::PreludeTruncatedDifference),
                vec![all, left],
            )?;
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeDrop))
            && let [of, count, items] = args.as_ref()
        {
            let all = content_length(cx, levels, locals, items, of, next)?;
            let Some(all) = all else {
                return Ok(None);
            };
            break 'read call(
                cx,
                builtins.global(Known::PreludeTruncatedDifference),
                vec![all, *count],
            )?;
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeUpdate))
            && let [of, cells, _, _] = args.as_ref()
        {
            let cell = cell_of(cx, *of)?;
            break 'read content_length(cx, levels, locals, cells, &cell, next)?;
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeSetNth))
            && let [of, items, _, _] = args.as_ref()
        {
            break 'read content_length(cx, levels, locals, items, of, next)?;
        }
        if let Some(args) = args_of(builtins.global(Known::PreludeContents))
            && let [of, items] = args.as_ref()
        {
            break 'read content_length(cx, levels, locals, items, of, next)?;
        }
        // A term of type `Array(T, m)` is a content of `m` cells.
        let depth = locals.depth();
        let term = quote_at(cx, depth, &rest, QuoteMode::Folded, next)?;
        if let Ok(ty) = type_of_at(cx, levels, locals, term, next)
            && let Value::Array(parts) = force_at(cx, ty, next)?
        {
            break 'read Some(parts.1);
        }
        call(cx, builtins.global(Known::PreludeLength), vec![*item, rest])?
    };
    let Some(of_rest) = of_rest else {
        return Ok(None);
    };
    if written == 0 {
        return Ok(Some(of_rest));
    }
    if let Some(counted) = of_rest.as_nat() {
        let total = counted + BigUint::from(written);
        return Ok(Some(Value::Nat(cx.region().nat(total))));
    }
    call(
        cx,
        builtins.global(Known::PreludeNaturalSum),
        vec![Value::Nat(cx.region().nat(BigUint::from(written))), of_rest],
    )
}

/// Whether `found` is an array type and `expected` the type of its content:
/// an erased value of `Array(T, n)` is a `List(Content(T))` (`lang.md`
/// 2.10). The length is forgotten, so nothing is owed.
fn is_array_as_content<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    found: &Value<'r>,
    expected: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let Value::Array(parts) = force_at(cx, *found, rec)? else {
        return Ok(false);
    };
    let builtins = *cx.signature().builtins();
    let (Some(list), Some(content)) = (
        builtins.type_con(Known::PreludeList),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(false);
    };
    let cell = crate::make::type_con_value(cx, content, cx.region().run(vec![parts.0]));
    let cells = crate::make::type_con_value(cx, list, cx.region().run(vec![cell]));
    same(cx, levels, depth, expected, &cells, rec)
}

/// Whether a list literal fits an array type: `[a, b]` fits `[T; n]` when
/// each element is a `T` and the number of elements converts with `n`, and
/// `[e; m]` when `e` is a `T` and `m` converts with `n` (`lang.md` 2.10,
/// 2.11). `None` when the term is no literal, the type no array, or the
/// literal is written at another element type, which the caller types as
/// it types anything else.
fn array_literal<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    expected: &Value<'r>,
    rec: u32,
) -> Result<Option<bool>, CoreError> {
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if !matches!(node, Term::List(..) | Term::Repeat(..)) {
        return Ok(None);
    }
    let Value::Array(parts) = force_at(cx, *expected, rec)? else {
        return Ok(None);
    };
    let (elem, len) = (parts.0, parts.1);
    let depth = locals.depth();
    let (Term::List(written, _) | Term::Repeat(written, ..)) = node else {
        return Ok(None);
    };
    // A literal written at another element type is a list, which is typed
    // as any term is: a list of contents stands for an erased array.
    let written = type_value(cx, levels, locals, written, rec)?;
    if !same(cx, levels, depth, &written, &elem, rec)? {
        return Ok(None);
    }
    let count = match node {
        Term::List(_, items) => {
            let items = cx.store().terms(items).to_vec();
            for item in &items {
                of_type(cx, levels, locals, *item, &elem, rec)?;
            }
            Value::Nat(cx.region().nat(BigUint::from(items.len())))
        }
        Term::Repeat(_, item, count) => {
            of_type(cx, levels, locals, item, &elem, rec)?;
            is_nat(cx, levels, locals, count, rec)?;
            let env = *locals.env();
            eval_at(cx, &env, count, rec)?
        }
        _ => return Ok(None),
    };
    Ok(Some(same(cx, levels, depth, &count, &len, rec)?))
}

/// Checks that a term is a `Natural`: the length of an array, the count of a
/// `[e; n]`.
fn is_nat<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    rec: u32,
) -> Result<(), CoreError> {
    let ty = type_of_at(cx, levels, locals, term, rec)?;
    let nat = cx
        .signature()
        .builtins()
        .type_con(Known::PreludeNatural)
        .ok_or(CoreError::BadId)?;
    match force_at(cx, ty, rec)? {
        Value::TypeCon(id, args, ..) if id == nat && args.is_empty() => Ok(()),
        _ => Err(CoreError::Malformed),
    }
}

/// `List(elem)`, the prelude's list.
fn list_of<'r>(cx: &Cx<'r>, elem: Value<'r>) -> Result<Value<'r>, CoreError> {
    let list = cx
        .signature()
        .builtins()
        .type_con(Known::PreludeList)
        .ok_or(CoreError::BadId)?;
    Ok(crate::make::type_con_value(
        cx,
        list,
        cx.region().run([elem]),
    ))
}

/// `Content(elem)`, the prelude's content of one cell.
fn cell_of<'r>(cx: &Cx<'r>, elem: Value<'r>) -> Result<Value<'r>, CoreError> {
    let cell = cx
        .signature()
        .builtins()
        .type_con(Known::PreludeContent)
        .ok_or(CoreError::BadId)?;
    Ok(crate::make::type_con_value(
        cx,
        cell,
        cx.region().run([elem]),
    ))
}

/// The type `[T; n]` is a type when `T` is a type of class `linear` or `free` and `n`
/// a `Natural` (`lang.md` 2.10): a cell of a ghost holds nothing.
fn array_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    elem: TermId,
    len: TermId,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let elem = type_value(cx, levels, locals, elem, rec)?;
    if class4_at(cx, locals, &elem)? == Class4::Zero {
        return Err(CoreError::Malformed);
    }
    is_nat(cx, levels, locals, len, rec)?;
    Ok(Value::Sort(levels.fresh(), SortClass::Any))
}

/// The arguments of a call of the global, as the value stands, unfolded or
/// not: a fact is read by its head before its definition is opened.
fn call_args<'r>(value: &Value<'r>, global: GlobalId) -> Option<Args<'r>> {
    match value {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)
            if *id == global =>
        {
            match spine.as_slice() {
                [Elim::App(args)] => Some(*args),
                _ => None,
            }
        }
        _ => None,
    }
}

/// True when two values are decided equal (`lang.md` 3.1): they convert, or
/// a local in scope is an `Equal` between them, either way round.
fn decided_equal<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    one: &Value<'r>,
    other: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let depth = locals.depth();
    if same(cx, levels, depth, one, other, rec)? {
        return Ok(true);
    }
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        return Ok(false);
    };
    let mut sides = Vec::new();
    for entry in &locals.entries {
        if let Value::TypeCon(id, args, ..) = force_at(cx, entry.ty, rec)?
            && id == eq
            && let [_, left, right] = args.as_ref()
        {
            sides.push((*left, *right));
        }
    }
    for (left, right) in sides {
        if (same(cx, levels, depth, &left, one, rec)?
            && same(cx, levels, depth, &right, other, rec)?)
            || (same(cx, levels, depth, &left, other, rec)?
                && same(cx, levels, depth, &right, one, rec)?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether two types have one layout (`lang.md` 4.6): the same type once the
/// erased parameters that size nothing are removed, with every array length
/// in them decided equal: the two convert, or an
/// `Equal` in scope says so (`lang.md` 3.1). Two types that convert have one
/// layout. Both types stand under the binders of `locals`.
///
/// # Cost
///
/// One walk of both types together, each node first compared with
/// [`convert_at`], so a deep type is compared again at each level it is read
/// at. For each erased parameter of a type former that it has to decide it
/// reads every field of every constructor of the former twice, under fresh
/// variables (the walk stops on a type it is already reading). So its cost
/// grows with the product of the erased parameters and the fields of the
/// formers the types name, and each step is a conversion and a class walk.
/// Array lengths are decided with [`has_length`]'s scan of the scope.
///
/// # Invariants
///
/// `locals` is left as it was found.
///
/// # Called by
///
/// `lus_elab::block::fits`.
pub fn same_layout<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Result<bool, CoreError> {
    layout_at(cx, levels, locals, one, other, Layout::TOP, 0)
}

/// Where a walk of [`same_layout`] stands: the types whose constructors it
/// is reading, outermost first.
#[derive(Clone, Copy)]
struct Layout<'a> {
    /// The types whose fields are being read to find which of their
    /// parameters their layout depends on.
    visiting: &'a [TypeConId],
}

impl Layout<'_> {
    /// The start of a walk: no type being read.
    const TOP: Layout<'static> = Layout { visiting: &[] };
}

/// The former whose arguments [`args_layout`] reads: a type, whose
/// constructors say which erased parameter is part of its layout; or a global
/// with no constructors to read, all of whose parameters are.
#[derive(Clone, Copy)]
enum Former {
    Type(TypeConId),
    Opaque,
}

/// The walk of [`same_layout`].
fn layout_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    one: &Value<'r>,
    other: &Value<'r>,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let depth = locals.depth();
    if same(cx, levels, depth, one, other, next)? {
        return Ok(true);
    }
    let one = force_at(cx, *one, next)?;
    let other = force_at(cx, *other, next)?;
    match (&one, &other) {
        (Value::Array(left), Value::Array(right)) => Ok(layout_at(
            cx, levels, locals, &left.0, &right.0, walk, next,
        )? && decided_equal(
            cx, levels, locals, &left.1, &right.1, next,
        )?),
        (Value::TypeCon(left_id, left, at), Value::TypeCon(right_id, right, ..))
            if left_id == right_id =>
        {
            let (params, indices) = {
                let decl = cx.signature().type_con(*left_id).ok_or(CoreError::BadId)?;
                (decl.own_params, decl.own_indices)
            };
            let mut binders = cx
                .store()
                .telescope(params)
                .ok_or(CoreError::BadId)?
                .to_vec();
            binders.extend_from_slice(cx.store().telescope(indices).ok_or(CoreError::BadId)?);
            let args = (left.as_ref(), right.as_ref());
            let env = crate::eval::former_env(cx, *left_id, *at);
            let former = (Former::Type(*left_id), binders.as_slice(), env);
            args_layout(cx, levels, locals, former, args, walk, next)
        }
        (
            Value::Rigid(Head::Global(left_id, ..), left),
            Value::Rigid(Head::Global(right_id, ..), right),
        ) if left_id == right_id => {
            let (left, right) = match (left.as_slice(), right.as_slice()) {
                ([Elim::App(left)], [Elim::App(right)]) => (*left, *right),
                _ => return Ok(false),
            };
            let declared = cx.signature().global(*left_id).ok_or(CoreError::BadId)?.ty;
            let ty = eval_at(cx, &Env::empty(), declared, next)?;
            let Value::Pi(closure, _) = force_at(cx, ty, next)? else {
                return Ok(false);
            };
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let args = (left.as_ref(), right.as_ref());
            let former = (Former::Opaque, binders.as_slice(), closure.env);
            args_layout(cx, levels, locals, former, args, walk, next)
        }
        (Value::TupleTy(left, _), Value::TupleTy(right, _)) => {
            let here = locals.len();
            let made = tuple_layout(cx, levels, locals, (left, right), walk, next);
            locals.truncate(here);
            made
        }
        _ => Ok(false),
    }
}

/// The arguments of one former on both sides, each binder read at the
/// arguments before it on the left. A type argument has one layout on both.
/// An erased one is part of the layout only when the former's layout depends
/// on it, and is then decided equal (`lang.md` 4.6 and 3.1). Any other is
/// decided equal.
fn args_layout<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    (former, binders, mut env): (Former, &[Binder], Env<'r>),
    (left, right): (&[Value<'r>], &[Value<'r>]),
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    if left.len() != right.len() || left.len() != binders.len() {
        return Ok(false);
    }
    for (position, ((binder, one), other)) in binders.iter().zip(left).zip(right).enumerate() {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        env = env.push(cx.region(), *one);
        let fits = if matches!(force_at(cx, ty, rec)?, Value::Sort(..)) {
            layout_at(cx, levels, locals, one, other, walk, rec)?
        } else if class_at(cx, locals, binder.written, &ty)? == Class::Zero
            && !ends_in_sort(cx, locals.depth(), ty, rec)?
        {
            let depth = locals.depth();
            same(cx, levels, depth, one, other, rec)?
                || !sizes(cx, levels, locals, former, position, walk, rec)?
                || decided_equal(cx, levels, locals, one, other, rec)?
        } else {
            decided_equal(cx, levels, locals, one, other, rec)?
        };
        if !fits {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the layout of the former depends on its erased parameter at the
/// position (`lang.md` 4.6): the parameter sizes an array in
/// a runtime field of one of the type's constructors, directly or through a
/// type that takes it as such a parameter. A type read inside itself counts
/// all its parameters, which may ask too much but never too little.
fn sizes<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    former: Former,
    position: usize,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let id = match former {
        Former::Type(id) => id,
        Former::Opaque => return Ok(true),
    };
    if walk.visiting.contains(&id) {
        return Ok(true);
    }
    let mut visiting = walk.visiting.to_vec();
    visiting.push(id);
    let inner = Layout {
        visiting: &visiting,
    };
    let here = locals.len();
    let found = fields_move(cx, levels, locals, id, position, inner, rec);
    locals.truncate(here);
    found
}

/// Whether some runtime field of a constructor of the type changes its
/// layout when the parameter at the position is another value. Each field
/// is read twice: under fresh variables, and with that parameter fresh on
/// its own. A position past the parameters is an index, which no field
/// names; its value can only pick the earlier fields, so each field is read
/// under two fresh sets of earlier fields instead. The fresh variables are
/// pushed on `locals`, and the caller takes them back.
fn fields_move<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    id: TypeConId,
    position: usize,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let (params, ctors) = {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        (decl.own_params, decl.ctors.clone())
    };
    let params = cx
        .store()
        .telescope(params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let on_index = position >= params.len();
    let (mut left, mut right) = (Env::empty(), Env::empty());
    for (at, binder) in params.iter().enumerate() {
        let ty = eval_at(cx, &left, binder.ty, rec)?;
        let level = locals.push_bound(ty);
        left = left.push(cx.region(), Value::var(level));
        if at == position {
            let apart = locals.push_bound(ty);
            right = right.push(cx.region(), Value::var(apart));
        } else {
            right = right.push(cx.region(), Value::var(level));
        }
    }
    for ctor in ctors {
        let fields = cx
            .signature()
            .ctor(ctor)
            .ok_or(CoreError::BadId)?
            .own_fields;
        let fields = cx
            .store()
            .telescope(fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let (mut one, mut other) = (left, right);
        for binder in &fields {
            let one_ty = eval_at(cx, &one, binder.ty, rec)?;
            let other_ty = eval_at(cx, &other, binder.ty, rec)?;
            if !is_erased(cx, locals, binder, &one_ty)?
                && !layout_at(cx, levels, locals, &one_ty, &other_ty, walk, rec)?
            {
                return Ok(true);
            }
            let level = locals.push_bound(one_ty);
            one = one.push(cx.region(), Value::var(level));
            if on_index {
                let apart = locals.push_bound(other_ty);
                other = other.push(cx.region(), Value::var(apart));
            } else {
                other = other.push(cx.region(), Value::var(level));
            }
        }
    }
    Ok(false)
}

/// Whether a type ends in a sort after its parameters: a family of types,
/// such as `function (Natural) -> Type`, picks the type of what a former holds,
/// so it is part of the layout even where it is erased (`lang.md` 4.6).
fn ends_in_sort<'r>(cx: &Cx<'r>, depth: Lvl, ty: Value<'r>, rec: u32) -> Result<bool, CoreError> {
    let mut ty = ty;
    let mut depth = depth.0;
    for _ in 0..MAX_DEPTH {
        match force_at(cx, ty, rec)? {
            Value::Sort(..) => return Ok(true),
            Value::Pi(closure, _) => {
                let len = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..len)
                    .map(|at| Value::var(Lvl(depth.saturating_add(at))))
                    .collect();
                ty = close_body(cx, &closure, &fresh, rec)?;
                depth = depth.saturating_add(len);
            }
            _ => return Ok(false),
        }
    }
    Err(CoreError::TooDeep)
}

/// Two tuple types field by field, each field under the same fresh variables
/// for the fields before it. The fields are left pushed: the caller takes
/// them back.
fn tuple_layout<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    (left, right): (&crate::value::Closure<'r>, &crate::value::Closure<'r>),
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let left_binders = cx
        .store()
        .telescope(left.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let right_binders = cx
        .store()
        .telescope(right.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let (mut left_env, mut right_env) = (left.env, right.env);
    let (mut left_at, mut right_at) = (left_binders.iter(), right_binders.iter());
    let (mut one, mut other) = (left_at.next(), right_at.next());
    // An erased field is no part of the layout: each side drops its own, and
    // the fields left are compared in order (`lang.md` 4.6 and 5).
    loop {
        let one_field = match one {
            Some(binder) => {
                let ty = eval_at(cx, &left_env, binder.ty, rec)?;
                let erased = is_erased(cx, locals, binder, &ty)?;
                Some((binder, ty, erased))
            }
            None => None,
        };
        let other_field = match other {
            Some(binder) => {
                let ty = eval_at(cx, &right_env, binder.ty, rec)?;
                let erased = is_erased(cx, locals, binder, &ty)?;
                Some((binder, ty, erased))
            }
            None => None,
        };
        match (one_field, other_field) {
            (None, None) => return Ok(true),
            (Some((_, one_ty, true)), Some((_, _, true))) => {
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(cx.region(), Value::var(level));
                right_env = right_env.push(cx.region(), Value::var(level));
                (one, other) = (left_at.next(), right_at.next());
            }
            (Some((_, one_ty, true)), _) => {
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(cx.region(), Value::var(level));
                one = left_at.next();
            }
            (_, Some((_, other_ty, true))) => {
                let level = locals.push_bound(other_ty);
                right_env = right_env.push(cx.region(), Value::var(level));
                other = right_at.next();
            }
            (Some((one_binder, one_ty, false)), Some((other_binder, other_ty, false))) => {
                if one_binder.written != other_binder.written
                    || !layout_at(cx, levels, locals, &one_ty, &other_ty, walk, rec)?
                {
                    return Ok(false);
                }
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(cx.region(), Value::var(level));
                right_env = right_env.push(cx.region(), Value::var(level));
                (one, other) = (left_at.next(), right_at.next());
            }
            _ => return Ok(false),
        }
    }
}

/// Whether a field of a tuple is erased: written `ghost`, or of a type of class
/// `ghost`. It occupies no bits.
fn is_erased<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    binder: &Binder,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    Ok(
        binder.written == Written::Ghost
            || class_at(cx, locals, binder.written, ty)? == Class::Zero,
    )
}

// ---- fields and binders -----------------------------------------------------

/// What `ty` computes to where it is an `Equal` whose row is a tuple
/// (`lang.md` 1.5); `None` for any other type.
///
/// # Cost
///
/// One force, and for an `Equal` one [`crate::equality::unfold_eq`].
fn equality_row<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::TypeCon(id, args, ..) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    if cx.signature().builtins().type_con(Known::PreludeEqual) != Some(id) {
        return Ok(None);
    }
    let [ty, left, right] = args.as_slice() else {
        return Ok(None);
    };
    let (ty, left, right) = (*ty, *left, *right);
    let names = [lus_term::ids::Name(0); 4];
    let row = crate::equality::unfold_eq(cx, depth, (&ty, &left, &right), names, rec)?;
    Ok(match row {
        Some(row) if matches!(force_at(cx, row, rec)?, Value::TupleTy(..)) => Some(row),
        _ => None,
    })
}

/// The mark written on one field of a tuple or of a value of a type with one
/// constructor, and its type (`lang.md` 2.10). [`class_at`] gives its class.
///
/// The type of field `n` stands under the parameters of the type and the
/// projections `base.0 ... base.(n - 1)`, so the base is needed and not only
/// its type. A constructor that refines an index takes a path too: its fields
/// name the parameters and never the indices, so the indices of the base are
/// not read (`lang.md` 2.10).
///
/// One [`field_type_at`] at depth 0.
pub fn field_type<'r>(
    cx: &Cx<'r>,
    base: &Value<'r>,
    base_type: &Value<'r>,
    field: u32,
) -> Result<(Written, Value<'r>), CoreError> {
    field_type_at(cx, base, base_type, field, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Forces the type of the base once, copies the binders of its record (linear
/// in the number of fields), and projects the value of every field before the
/// one asked for to build the environment its type stands in. So one call is
/// linear in the number of the field plus the width of the record, and a path
/// of `k` fields costs `k` such calls.
///
/// # Called by
///
/// `crate::check::usage::Walk::path_class`,
/// `crate::check::usage::Walk::walk_leaves`,
/// `crate::check::usage::Walk::path_type`,
/// `crate::check::action::path_type`, `lus_elab::cases::split_by_case`.
pub fn field_type_at<'r>(
    cx: &Cx<'r>,
    base: &Value<'r>,
    base_type: &Value<'r>,
    field: u32,
    rec: u32,
) -> Result<(Written, Value<'r>), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let forced = force_at(cx, *base_type, next)?;
    // A proof of `Equal` that computes to a tuple has the fields of that
    // tuple, each the equality of a field of the two sides (`lang.md` 1.5).
    if let Value::TypeCon(id, args, ..) = &forced
        && cx.signature().builtins().type_con(Known::PreludeEqual) == Some(*id)
        && let [ty, left, right] = args.as_slice()
    {
        return match crate::equality::field_of_eq(cx, base, (ty, left, right), field, next)? {
            Some(found) => Ok((Written::None, found)),
            None => Err(CoreError::Malformed),
        };
    }
    match forced {
        Value::TupleTy(closure, _) => {
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            field_under(cx, closure.env, &binders, base, field, next)
        }
        Value::TypeCon(id, args, at) => {
            let (only, params_id) = {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                // A path is allowed on a type with exactly one constructor,
                // but a quotient, whose value only a `match` reads (`lang.md`
                // 2.6).
                let [only] = decl.ctors.as_slice() else {
                    return Err(CoreError::Malformed);
                };
                if crate::quotient::is_quotient(cx.signature(), id) {
                    return Err(CoreError::Malformed);
                }
                (*only, decl.own_params)
            };
            let params = cx.store().telescope_len(params_id) as usize;
            let decl = *cx.signature().ctor(only).ok_or(CoreError::BadId)?;
            let binders = cx
                .store()
                .telescope(decl.own_fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            // The fields of the constructor stand under the parameters of the
            // type, which the scrutinee's type holds first.
            let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
            let env = crate::eval::former_env(cx, id, at).extend(cx.region(), given);
            field_under(cx, env, &binders, base, field, next)
        }
        // A field of anything else is a term that cannot be.
        _ => Err(CoreError::Malformed),
    }
}

/// One binder of a list of fields, with the fields before it standing for the
/// projections of the base.
fn field_under<'r>(
    cx: &Cx<'r>,
    mut env: Env<'r>,
    binders: &[Binder],
    base: &Value<'r>,
    field: u32,
    rec: u32,
) -> Result<(Written, Value<'r>), CoreError> {
    let wanted = field as usize;
    for (at, binder) in binders.iter().enumerate() {
        if at == wanted {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            return Ok((binder.written, ty));
        }
        let value = project_at(cx, *base, count(at), binder.name, rec)?;
        env = env.push(cx.region(), value);
    }
    // A field past the last one is a term that cannot be.
    Err(CoreError::Malformed)
}

/// The class a binder is declared of, from what is written on it and the
/// class of its type where it stands (`lang.md` 1.1 and 1.2): `ghost T` is `ghost`,
/// `linear T` is `linear`, `tracked T` is `tracked`, or `ghost` where `T` is of class `ghost`
/// there and holds nothing used once, and otherwise the class of `T`, where
/// a class that is not known counts as `linear`. `ty` stands under the
/// binders of `locals`.
///
/// # Cost
///
/// One [`class_above`] with nothing above: see it.
///
/// # Mirrors
///
/// `lus_kernel::class::declared` checks this again: the class a binder is
/// declared of from its mark and its type (`lang.md` 1.2).
/// `lus_kernel::class::counting` checks this again: the class a binder counts
/// at, an unknown class counting as one (`lang.md` 1.2).
///
/// # Called by
///
/// `crate::check::usage::Walk::held`, `crate::check::usage::Walk::app`,
/// `crate::check::usage::Walk::binding`, [`callee_binders_at`].
pub fn class_at<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    written: Written,
    ty: &Value<'r>,
) -> Result<Class, CoreError> {
    class_above(cx, locals, &[], written, ty)
}

/// The same, for a type that stands under the binders of `locals` and then
/// under variables whose types are `above`, the first at the level just past
/// `locals`.
///
/// # Cost
///
/// A mark written `ghost` or `linear` answers at once. Otherwise one class walk of `ty`
/// with [`class_of`], or [`class_held_tracked`] for a `tracked` mark; the walk
/// reads the type of a variable through a closure that clones it out of
/// `locals`.
///
/// # Called by
///
/// [`class_at`], `crate::check::tokens::Record::classes`.
pub fn class_above<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    above: &[Value<'r>],
    written: Written,
    ty: &Value<'r>,
) -> Result<Class, CoreError> {
    match written {
        Written::Ghost => return Ok(Class::Zero),
        // `linear` stands only on a type of class `free` (`lang.md` 1.2), and there
        // it asks for exactly one use.
        Written::Once => return Ok(Class::One),
        Written::Tracked | Written::None => {}
    }
    let depth = locals.depth();
    let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
        None => locals.ty(level).cloned(),
        Some(at) => above.get(at as usize).cloned(),
    };
    let top = Lvl(depth.0.saturating_add(count(above.len())));
    let seen = class::Locals::Lookup(top, &lookup);
    if written == Written::Tracked {
        // `tracked` owns the value out of the program. The mark is read at
        // each instance: where the type is of class `ghost` there, with no field
        // that may be used once, the binder holds a fact and nothing is
        // counted; where it is of class `free`, the binder only mentions the
        // value, which has nothing to count (`lang.md` 1.2).
        return Ok(match class_held_tracked(cx, seen, ty)? {
            Class4::Zero | Class4::Many => Class::Zero,
            _ => Class::Tracked,
        });
    }
    let found = class_of(cx, seen, ty)?;
    Ok(found.counts_as())
}

/// The class a field is held at in a value held at `holder`, by the table of
/// `lang.md` 2.4, from the mark written on the field and its type where it
/// stands. A value held `tracked` reads a field with nothing written whose
/// type is a `ghost type` as what the fields of that type give, so that the tail
/// of a list of tokens holds its tokens too. An argument of a constructor is
/// counted at the same class where the value is built.
///
/// # Cost
///
/// One class walk of `ty`, [`class_held_tracked`] for a field with no mark in a
/// value held `tracked` and [`class_at`] otherwise.
///
/// # Mirrors
///
/// `lus_kernel::class::field_held` checks this again: the class a field is held
/// at inside a value of a given class (`lang.md` 2.4).
///
/// # Called by
///
/// `crate::check::usage::Walk::path_class`,
/// `crate::check::usage::Walk::walk_leaves`,
/// `crate::check::usage::Walk::branch`, [`ctor_branch`].
pub fn held_at<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    holder: Class,
    written: Written,
    ty: &Value<'r>,
) -> Result<Class, CoreError> {
    let field = match (holder, written) {
        (Class::Tracked, Written::None) => {
            let lookup = |level: Lvl| locals.ty(level).cloned();
            let seen = class::Locals::Lookup(locals.depth(), &lookup);
            class_held_tracked(cx, seen, ty)?.counts_as()
        }
        _ => class_at(cx, locals, written, ty)?,
    };
    Ok(held_in(holder, field))
}

/// The class each argument of a call stands at: the class of each binder of
/// the callee with the telescope opened on the arguments, so that a binder
/// whose type mentions an earlier one has the class of its instance
/// (`lang.md` 1.3, rule 2). The callee's type and the arguments stand under
/// the binders of `locals`.
///
/// # Cost
///
/// One [`callee_binders_at`] at depth 0: see it.
pub fn callee_binders<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    callee_type: &Value<'r>,
    args: &[Value<'r>],
) -> Result<Vec<Class>, CoreError> {
    callee_binders_at(cx, locals, callee_type, args, 0)
}

/// The same, counting from a depth a caller already reached: the type of a
/// callee that stands under binders was found at that depth, and forcing it
/// here is one step more and not a walk of its own.
///
/// # Cost
///
/// Forces the callee type once, opens its telescope on the arguments with
/// [`open_telescope`] (each binder type evaluated once), and then calls
/// [`class_at`] once per binder: one class walk of each binder type.
///
/// # Called by
///
/// [`callee_binders`], `crate::check::closed::Walk::app`.
pub fn callee_binders_at<'r>(
    cx: &Cx<'r>,
    locals: &Locals<'r>,
    callee_type: &Value<'r>,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Vec<Class>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let Value::Pi(closure, _) = force_at(cx, *callee_type, depth)? else {
        return Err(CoreError::Malformed);
    };
    let opened = open_telescope(cx, &closure, args, depth)?;
    let mut classes = Vec::with_capacity(opened.len());
    for binder in &opened {
        classes.push(class_at(cx, locals, binder.written, &binder.ty)?);
    }
    Ok(classes)
}

// ---- branches ---------------------------------------------------------------

/// What [`enter_branch`] pushed, so that [`leave_branch`] takes back exactly
/// that.
///
/// # Invariants
///
/// `fields` and `marks` have the same length and order: the mark written on
/// each field is the one at the same place. `hypotheses` are the levels after
/// the fields. `defs` and `locals` are the sizes [`leave_branch`] cuts the
/// context and the scope back to; nothing else is undone.
#[derive(Clone, Debug)]
pub struct Entered {
    /// How many local definitions the context held before the branch.
    pub defs: u32,
    /// How many binders `Locals` held before the branch.
    pub locals: usize,
    /// The fields the branch brought into scope, in order, each with the
    /// class it is held at: the table of `lang.md` 2.4 at the class the
    /// scrutinee's type gives it, each field read at the instance that type
    /// gives (`lang.md` 1.3, rule 2).
    pub fields: Vec<(Lvl, Class)>,
    /// The mark written on each of those fields, in the same order. The
    /// class a field is held at is read off it, its type and the class the
    /// scrutinee is held at ([`held_at`]).
    pub marks: Vec<Written>,
    /// The level the scrutinee's own definition was pushed at, when the branch
    /// gave it one.
    pub scrutinee: Option<Lvl>,
    /// The hypotheses of the branch, after its fields, in order. Each is an
    /// `Equal`, erased, of class `Zero`, and bound with no definition (`lang.md`
    /// 2.6).
    pub hypotheses: Vec<Lvl>,
}

/// Goes into one branch of a `match`: its fields come into scope with their
/// types, and what the branch teaches becomes local definitions (`lang.md`
/// 2.6), so
/// that a type which only reduces under the equations of the branch reduces
/// here too.
///
/// It replays the match equations in source order: the fields first, then the
/// definitions index unification found, then the scrutinee's own,
/// last, when the scrutinee is a variable that nothing has defined yet. The
/// equations are the constructor's result indices against the indices of the
/// scrutinee's type. The hypotheses of the branch come into scope after all
/// of that, each an erased `Equal` with no definition.
///
/// A `No` here is `CoreError::Unreachable`: the indices rule the constructor
/// out, which only a copy of a checked body with values for its keys meets
/// (`lang.md` 2.15), and the branch cannot be reached in it. At an `Open`
/// the scrutinee keeps no definition, as it and the constructor have types
/// with different indices. The hypotheses are exactly the ones the branch
/// owes, in order: `Equal(T, e, .C(fields))` when every equation held,
/// `Equal(T, e, (fields))` for a tuple, and the equations left open, up to the
/// first whose two sides have two types, when one stayed open; a program
/// with no `Equal` states none. A written list may also be what the
/// unification leaves of it, read as it reads the equations of the branch,
/// which is what a copy of a body for a key's value has: see
/// [`branch_hypotheses`]. Any other list is `CoreError::Malformed`.
/// Nothing is left pushed on any error path.
///
/// A catch-all is not a branch: `default` stands under no binder and takes no
/// definition (`lang.md` 2.6), so a caller types it where the
/// `match` itself stands.
///
/// # Cost
///
/// One [`enter_branch_at`] at depth 0: see it.
pub fn enter_branch<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    data: MatchData,
    branch: BranchData,
) -> Result<Entered, CoreError> {
    enter_branch_at(cx, levels, locals, data, branch, 0)
}

/// The same, counting from a depth a caller already reached. A pass that types
/// the branches of a `match` it met deep inside a term uses this, so that one
/// count bounds the whole stack.
///
/// # Cost
///
/// Types and evaluates the scrutinee once, takes the class of its type, and
/// brings in each field: its type is evaluated once and its class is one class
/// walk ([`held_at`]). For a constructor it then evaluates three terms for each
/// index and unifies the equations of the indices one at a time with
/// [`unify_indices_at`], splitting two applications of one constructor into
/// their fields first, so it is linear in the size of the values compared plus
/// what the unification costs. The hypotheses are read once, and a second time
/// when the first reading is not what is owed; each is typed with
/// [`type_of_at`] and evaluated, and checked against what is owed with up to
/// three conversions.
///
/// # Invariants
///
/// On `Ok` the fields and hypotheses stay pushed on `locals`, and the
/// definitions the branch teaches stay in `cx`, until [`leave_branch`] is
/// called with the result. On an error nothing is left pushed.
///
/// # Mirrors
///
/// `lus_kernel::matching::branch_scope` checks this again: the scope of a
/// branch that takes the scrutinee apart (`lang.md` 2.6).
/// `lus_kernel::matching::open_branch` checks this again: the scope of a branch
/// for a walk over a checked body (`lang.md` 2.6).
///
/// # Called by
///
/// `crate::check::usage::Walk::branch`,
/// `crate::check::usage::Walk::close_refined`,
/// `crate::check::usage::Walk::facts_under`,
/// `crate::check::closed::Walk::matching`,
/// `crate::check::recursion::Walk::replay`, `lus_elab::matching::body_of`.
pub fn enter_branch_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    data: MatchData,
    branch: BranchData,
    rec: u32,
) -> Result<Entered, CoreError> {
    enter_branch_with(cx, levels, locals, (data, branch), Hypotheses::Checked, rec)
}

/// Whether the hypotheses a branch writes are checked against what the
/// scrutinee owes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Hypotheses {
    /// Checked: the term is being checked.
    Checked,
    /// Taken as written: the term was checked, at the class its sorts give.
    AsWritten,
}

/// [`enter_branch_at`] for a term the checker took, lowered at an instance:
/// the hypotheses are brought into scope as the branch writes them, and not
/// checked against what the scrutinee owes. A generic body is checked at the
/// class its sorts give, and an instance is not counted again (rule 2 of
/// `lang.md` 1.3): a call that is a term in the body, whose binding the
/// hypothesis reads through, may give a value used once at the instance,
/// where its binding has no definition (section 2.7).
///
/// # Cost
///
/// As [`enter_branch_at`], with the hypotheses read once and never compared.
///
/// # Invariants
///
/// As [`enter_branch_at`].
///
/// # Called by
///
/// `lus_backend::lower::erase::Scope::enter_branch`.
pub fn enter_lowered_branch<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    data: MatchData,
    branch: BranchData,
    rec: u32,
) -> Result<Entered, CoreError> {
    enter_branch_with(
        cx,
        levels,
        locals,
        (data, branch),
        Hypotheses::AsWritten,
        rec,
    )
}

/// [`enter_branch_at`] with the hypotheses read as `hypotheses` says.
fn enter_branch_with<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    (data, branch): (MatchData, BranchData),
    hypotheses: Hypotheses,
    rec: u32,
) -> Result<Entered, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let mut entered = Entered {
        defs: cx.def_count(),
        locals: locals.len(),
        fields: Vec::new(),
        marks: Vec::new(),
        scrutinee: None,
        hypotheses: Vec::new(),
    };
    match open_branch(
        cx,
        levels,
        locals,
        (&data, &branch),
        hypotheses,
        &mut entered,
        rec,
    ) {
        Ok(()) => Ok(entered),
        Err(error) => {
            cx.truncate_defs(entered.defs);
            locals.truncate(entered.locals);
            Err(error)
        }
    }
}

/// Leaves a branch: every local definition and every binder it pushed goes
/// away, and the scope is the one the `match` stands in.
///
/// # Cost
///
/// Linear in the number of binders and definitions the branch pushed.
///
/// # Called by
///
/// `crate::check::usage::Walk::branch`,
/// `crate::check::usage::Walk::close_refined`,
/// `crate::check::usage::Walk::facts_under`,
/// `crate::check::closed::Walk::matching`, `lus_elab::block::check_block`.
pub fn leave_branch<'r>(cx: &mut Cx<'r>, locals: &mut Locals<'r>, entered: Entered) {
    cx.truncate_defs(entered.defs);
    locals.truncate(entered.locals);
}

/// What a branch needs to know about what is taken apart.
struct Subject<'r> {
    /// Its type as typing found it.
    written: Value<'r>,
    /// The same, forced: a `TypeCon` or a `TupleTy`.
    forced: Value<'r>,
    /// The class its type gives it, which its fields are held in.
    holder: Class,
    /// The type the `match` names, which a constructor branch has to agree
    /// with.
    type_con: Option<TypeConId>,
    /// Where the scrutinee is written, which goes on the level edges that
    /// index unification records.
    origin: Origin,
}

/// The walk of [`enter_branch_at`], with nothing put back on an error: its
/// caller does that.
fn open_branch<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    (data, branch): (&MatchData, &BranchData),
    hypotheses: Hypotheses,
    entered: &mut Entered,
    rec: u32,
) -> Result<(), CoreError> {
    let written = type_of_at(cx, levels, locals, data.scrutinee, rec)?;
    // The same question typing the `match` asks, so that neither entry point
    // takes a scrutinee the other refuses.
    let forced = check_scrutinee(cx, data, &written, rec)?;
    let env = *locals.env();
    // The value the scrutinee has where the `match` stands: a binding is
    // read through to the value it was bound to, which the hypothesis of
    // the branch speaks of (`lang.md` 2.6).
    let scrutinee = see_through_local(cx, eval_at(cx, &env, data.scrutinee, rec)?, rec)?;
    // The scrutinee is a path (`lang.md` 2.10), and only a bare variable that
    // nothing has defined learns what the branch says it is.
    let variable = match &scrutinee {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(*level),
        _ => None,
    };
    // A name a binding gave a value stands for that value. A parameter does
    // not, nor a field of a pattern, whatever a branch said it is.
    let outer = locals.depth();
    let named = match cx.store().term(data.scrutinee) {
        Some(Term::Var(ix)) => Lvl::of_index(outer, ix),
        _ => None,
    };
    let binding = named.is_some_and(|own| locals.definition(own).is_some());
    // The fields are held by the table of `lang.md` 2.4, at the class the
    // type of the scrutinee gives it: none of a value out of the program is
    // held in it.
    let holder = class_at(cx, locals, Written::None, &written)?;
    let subject = Subject {
        written,
        forced,
        holder,
        type_con: data.type_con,
        origin: cx.store().origin(data.scrutinee).unwrap_or(Origin::CHECKER),
    };
    let taken = match branch.ctor {
        Some(_) => ctor_branch(cx, levels, locals, &subject, branch, entered, rec)?,
        None => Taken::Whole(tuple_branch(cx, locals, &subject, branch, entered, rec)?),
    };
    let indexed = match &subject.forced {
        Value::TypeCon(id, ..) => {
            let indices = cx
                .signature()
                .type_con(*id)
                .ok_or(CoreError::BadId)?
                .own_indices;
            cx.store().telescope_len(indices) > 0
        }
        _ => false,
    };
    let whole = matches!(taken, Taken::Whole(_));
    let mut refines = None;
    let owed = match taken {
        // The one hypothesis `Equal(e, .C(fields))`, or `Equal(e, (fields))` for a
        // tuple, at the scrutinee's type (`lang.md` 2.6). Its left side is
        // the value the scrutinee had.
        Taken::Whole(applied) => {
            if binding {
                fields_of_the_value(cx, outer, &scrutinee, &applied, rec)?;
            }
            // A name is refined in the whole context (`lang.md` 2.6): a
            // variable, and a binding, whose value inside the branch is the
            // constructor. One an enclosing branch defined keeps that value.
            let refined = if binding { named } else { variable };
            if let Some(level) = refined {
                let glue = match binding {
                    true => glue_of(locals.env(), level),
                    false => None,
                };
                let defined = match glue {
                    Some(glue) => cx.glued_def(level, glue).is_some(),
                    None => cx.def(level).is_some(),
                };
                if !defined {
                    refines = Some((level, applied, glue));
                }
            }
            vec![Owed {
                ty: subject.written,
                left: scrutinee,
                right: applied,
            }]
        }
        // The equations left open, each at the type of its sides.
        Taken::Open(kept) => kept
            .into_iter()
            .map(|equation| Owed {
                ty: equation.scrutinee_ty,
                left: equation.scrutinee,
                right: equation.ctor,
            })
            .collect(),
    };
    // The hypotheses are checked in the scope of the `match` with the
    // fields, before the branch refines the scrutinee: there every binding
    // is the value it had (`lang.md` 2.6).
    let owing = Owing {
        owed,
        indexed,
        whole,
    };
    let written = (branch.hypotheses, hypotheses);
    branch_hypotheses(cx, levels, locals, written, owing, entered, rec)?;
    if let Some((level, applied, glue)) = refines {
        match glue {
            Some(glue) => cx.push_glued_def(level, applied, glue),
            None => cx.push_def(level, applied),
        }
        entered.scrutinee = Some(level);
    }
    Ok(())
}

/// The cell of the value the binding at `level` is glued to, which a
/// definition of the binding is made for.
///
/// # Cost
///
/// One lookup of the environment at `level`: logarithmic in its length.
pub fn glue_of(env: &Env, level: Lvl) -> Option<usize> {
    match env.at_level(level)? {
        Value::Unfold(UnfoldHead::Local(own), _, value) if *own == level => Some(value.address()),
        _ => None,
    }
}

/// A binding is its value (`lang.md` 2.7). Where the value of the binding a
/// pattern takes apart is the constructor of the pattern applied to its
/// fields, or a tuple, each field the pattern binds is that field of the
/// value: the branch defines it so. A closed `Natural` above zero counts as
/// `.Successor` of the number before it (`lang.md` 2.6). `applied` is what the
/// branch takes the scrutinee to be, over the fields it bound past `outer`.
fn fields_of_the_value<'r>(
    cx: &mut Cx<'r>,
    outer: Lvl,
    scrutinee: &Value<'r>,
    applied: &Value<'r>,
    rec: u32,
) -> Result<(), CoreError> {
    let succ = cx
        .signature()
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor);
    let pairs: Vec<(Value, Value)> = match (force_at(cx, *scrutinee, rec)?, applied) {
        (Value::Tuple(_, given), Value::Tuple(_, bound)) if given.len() == bound.len() => {
            bound.iter().cloned().zip(given.iter().cloned()).collect()
        }
        (Value::Ctor(found, given, ..), Value::Ctor(ctor, bound, ..))
            if found == *ctor && given.len() == bound.len() =>
        {
            bound.iter().cloned().zip(given.iter().cloned()).collect()
        }
        (Value::Nat(number), Value::Ctor(ctor, bound, ..)) if succ == Some(*ctor) => {
            match (crate::nat::pred(&number), bound.as_ref()) {
                (Some(before), [only]) => vec![(*only, Value::Nat(cx.region().nat(before)))],
                _ => Vec::new(),
            }
        }
        _ => Vec::new(),
    };
    for (bound, given) in pairs {
        if let Value::Rigid(Head::Var(level), spine) = &bound
            && spine.is_empty()
            && *level >= outer
            && cx.def(*level).is_none()
        {
            cx.push_def(*level, given);
        }
    }
    Ok(())
}

/// What a branch takes the scrutinee to be.
enum Taken<'r> {
    /// Every index equation held: the constructor applied to the parameters
    /// and the fields, or the tuple of the fields.
    Whole(Value<'r>),
    /// An equation stayed open: the ones the branch keeps as its hypotheses,
    /// in order (`lang.md` 2.6).
    Open(Vec<Equation<'r>>),
}

/// One hypothesis a branch owes: `Equal(ty, left, right)`.
struct Owed<'r> {
    ty: Value<'r>,
    left: Value<'r>,
    right: Value<'r>,
}

/// What a branch owes, and what may stand before it.
struct Owing<'r> {
    /// The hypotheses the unification leaves the branch, in order.
    owed: Vec<Owed<'r>>,
    /// Whether the scrutinee's type has indices, so that index equations
    /// may come first.
    indexed: bool,
    /// Whether every index equation held.
    whole: bool,
}

/// One equation of indices: the side of the scrutinee's type and the side of
/// the constructor's result type, each with its own type, read where its
/// telescope puts it. Once an equation stays open, a later one whose type
/// mentions it can have two sides of two types (`lang.md` 2.6).
struct Equation<'r> {
    scrutinee: Value<'r>,
    scrutinee_ty: Value<'r>,
    ctor: Value<'r>,
    ctor_ty: Value<'r>,
}

/// The hypotheses of a branch come into scope after its fields, each under
/// the fields and the hypotheses before it (`lang.md` 2.6). Each has to be a
/// type, and that type exactly the `Equal` the branch owes, in order: `owed`.
/// Evaluation gives each the proof `.Reflexivity` when a constructor reaches the
/// branch, which only an `Equal` has. A hypothesis is a proof, erased, so it is
/// bound with no definition and nothing runs it. A program with no `Equal` can
/// state none, and its branches have none.
///
/// A body is checked once, generic in its keys, and a copy of it for a key
/// is that body with a value in place of the key (`lang.md` 2.15). The
/// check has to keep the copy typed. Under the value, the unification of
/// indices can go further than in the body: an equation it kept open is
/// now split, and some of its parts, or all, now hold. So where the written
/// list is not what is owed, it is read as the unification reads the
/// equations of the branch: see [`left_open`]. What stays open has to be
/// exactly what is owed. Where every equation of the branch held on a type
/// with indices and nothing written stays open, the written equations stand
/// for the `Equal` of the constructor, which a body with an open equation
/// never names.
fn branch_hypotheses<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    (hypotheses, how): (TelescopeId, Hypotheses),
    owing: Owing<'r>,
    entered: &mut Entered,
    rec: u32,
) -> Result<(), CoreError> {
    let binders = cx
        .store()
        .telescope(hypotheses)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEqual) else {
        if binders.is_empty() {
            return Ok(());
        }
        return Err(CoreError::Malformed);
    };
    let Owing {
        owed,
        indexed,
        whole,
    } = owing;
    let (start, first) = (locals.len(), entered.hypotheses.len());
    let read = read_hypotheses(cx, levels, locals, &binders, eq, false, entered, rec)?;
    if how == Hypotheses::AsWritten || owes(cx, levels, &read, &owed, rec)? {
        return Ok(());
    }
    // Read again, each side checked against its type, since a part that
    // holds is dropped and no comparison with what is owed types it.
    locals.truncate(start);
    entered.hypotheses.truncate(first);
    let read = read_hypotheses(cx, levels, locals, &binders, eq, true, entered, rec)?;
    let open = left_open(cx, levels, locals.depth(), read, rec)?;
    if owes(cx, levels, &open, &owed, rec)?
        || (indexed && whole && open.is_empty() && !binders.is_empty())
    {
        return Ok(());
    }
    Err(CoreError::Malformed)
}

/// One written hypothesis, read: `Equal(of, left, right)` at `depth`.
struct Read<'r> {
    of: Value<'r>,
    left: Value<'r>,
    right: Value<'r>,
    depth: Lvl,
}

/// Brings each hypothesis into scope after the ones before it, read as the
/// `Equal` its type has to be. With `typed`, each side of the `Equal` is checked
/// against the type it names: typing reads the type an `Equal` declares and
/// not its arguments.
#[allow(clippy::too_many_arguments)]
fn read_hypotheses<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    binders: &[Binder],
    eq: TypeConId,
    typed: bool,
    entered: &mut Entered,
    rec: u32,
) -> Result<Vec<Read<'r>>, CoreError> {
    let mut read = Vec::with_capacity(binders.len());
    for binder in binders {
        let sort = type_of_at(cx, levels, locals, binder.ty, rec)?;
        if !matches!(force_at(cx, sort, rec)?, Value::Sort(..)) {
            return Err(CoreError::Malformed);
        }
        let env = *locals.env();
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let Value::TypeCon(id, args, ..) = force_at(cx, ty, rec)? else {
            return Err(CoreError::Malformed);
        };
        let [of, left, right] = args.as_ref() else {
            return Err(CoreError::Malformed);
        };
        if id != eq || (typed && !sides_typed(cx, levels, locals, binder.ty, of, rec)?) {
            return Err(CoreError::Malformed);
        }
        read.push(Read {
            of: *of,
            left: *left,
            right: *right,
            depth: locals.depth(),
        });
        // In the body the hypothesis is read as every type there is: a
        // binding the branch refines is its constructor in it too.
        let level = locals.push_bound(ty);
        entered.hypotheses.push(level);
    }
    Ok(read)
}

/// Whether the written hypotheses are exactly the owed ones, in order.
fn owes<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    read: &[Read<'r>],
    owed: &[Owed<'r>],
    rec: u32,
) -> Result<bool, CoreError> {
    if read.len() != owed.len() {
        return Ok(false);
    }
    for (one, owed) in read.iter().zip(owed) {
        let holds = same(cx, levels, one.depth, &one.of, &owed.ty, rec)?
            && same(cx, levels, one.depth, &one.left, &owed.left, rec)?
            && same(cx, levels, one.depth, &one.right, &owed.right, rec)?;
        if !holds {
            return Ok(false);
        }
    }
    Ok(true)
}

/// What the written equations leave open, read as index unification reads
/// the equations of a branch (`lang.md` 2.6): one at a time, an equation
/// whose type has one value or whose two sides convert is dropped, one of
/// two applications of one constructor, or of two tuples, is split into its
/// fields, and the first
/// that neither holds nor splits stops the reading, kept with every one
/// after it as written. Nothing is solved here: the unification of the
/// branch already solved what it could, and its definitions are in force.
/// `depth` is where the last hypothesis stands.
fn left_open<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    read: Vec<Read<'r>>,
    rec: u32,
) -> Result<Vec<Read<'r>>, CoreError> {
    let mut queue: VecDeque<Equation> = read
        .into_iter()
        .map(|one| Equation {
            scrutinee: one.left,
            scrutinee_ty: one.of,
            ctor: one.right,
            ctor_ty: one.of,
        })
        .collect();
    let mut steps: u32 = rec;
    while let Some(equation) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if says_nothing(cx, depth, &equation.scrutinee_ty)?
            || same(cx, levels, depth, &equation.scrutinee, &equation.ctor, rec)?
        {
            continue;
        }
        if let Some(pairs) = split(cx, &equation, rec)? {
            for pair in pairs.into_iter().rev() {
                queue.push_front(pair);
            }
            continue;
        }
        queue.push_front(equation);
        break;
    }
    Ok(queue
        .into_iter()
        .map(|one| Read {
            of: one.scrutinee_ty,
            left: one.scrutinee,
            right: one.ctor,
            depth,
        })
        .collect())
}

/// Whether the two sides of `written`, an `Equal(T, l, r)` that evaluates to
/// one at `of`, are values of `T`.
fn sides_typed<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    written: TermId,
    of: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let Some(Term::App(_, args)) = cx.store().term(written) else {
        return Ok(false);
    };
    let [_, left, right] = *cx.store().terms(args) else {
        return Ok(false);
    };
    Ok(typed_against(cx, levels, locals, left, of, rec)?
        && typed_against(cx, levels, locals, right, of, rec)?)
}

/// Whether a term is a value of the type `expected`, its arguments typed
/// against the binders they fill: a constructor applied to its parameters
/// and fields, and a tuple, are read field by field, the erased ones
/// included; any other term by the type typing gives it. A binder whose type
/// is a sort takes a type, which a sort holds by its class and not by
/// conversion, and one whose type is an array takes a list of its length,
/// so neither is compared here.
///
/// Typing reads the type a term declares and does not type its arguments.
/// This is the check where `lang.md` asks a value of a type of what is
/// given: the content of a mend (2.10) and the arguments of the functions
/// of a read and a write.
///
/// # Cost
///
/// For a constructor applied to arguments or a tuple, it evaluates every
/// argument whole, opens the telescope, and recurses on each argument against
/// its binder type; and then, at every level, it types the term with
/// [`type_of_at`] and converts the type with `expected`. A constructor nested
/// `d` deep is therefore evaluated again at each of its `d` levels. A sort or
/// an array type answers at once.
///
/// # Mirrors
///
/// `lus_kernel::typing::check` checks this again: a term is a value of the type
/// its place states, field by field (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::check::usage::Walk::app`, `crate::check::tokens::At::mend`.
pub fn typed_against<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    term: TermId,
    expected: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    // A list stands where an array is asked, and its length is a fact the
    // elaborator decided (`lang.md` 2.10): no conversion makes it an array.
    let array = cx.signature().builtins().global(Known::PreludeArray);
    match force_at(cx, *expected, next)? {
        Value::Sort(..) | Value::Array(..) => return Ok(true),
        Value::Rigid(Head::Global(id, ..), _) if Some(id) == array => return Ok(true),
        _ => {}
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let parts = match node {
        Term::App(fun, args) if matches!(cx.store().term(fun), Some(Term::Ctor(..))) => {
            let callee = type_of_at(cx, levels, locals, fun, next)?;
            Some((callee, cx.store().terms(args).to_vec(), false))
        }
        Term::Tuple(ty, fields) => {
            let env = *locals.env();
            let ty = eval_at(cx, &env, ty, next)?;
            Some((ty, cx.store().terms(fields).to_vec(), true))
        }
        _ => None,
    };
    if let Some((ty, args, tuple)) = parts {
        let env = *locals.env();
        let mut values = Vec::with_capacity(args.len());
        for arg in &args {
            values.push(eval_at(cx, &env, *arg, next)?);
        }
        let closure = match force_at(cx, ty, next)? {
            Value::Pi(closure, _) if !tuple => closure,
            Value::TupleTy(closure, _) if tuple => closure,
            _ => return Err(CoreError::Malformed),
        };
        let binders = open_telescope(cx, &closure, &values, next)?;
        if binders.len() != args.len() {
            return Ok(false);
        }
        for (arg, binder) in args.iter().zip(&binders) {
            if !typed_against(cx, levels, locals, *arg, &binder.ty, next)? {
                return Ok(false);
            }
        }
    }
    let found = type_of_at(cx, levels, locals, term, next)?;
    same(cx, levels, locals.depth(), &found, expected, next)
}

/// Whether two values at `depth` convert, with nothing unknown solved by the
/// question.
fn same<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value<'r>,
    other: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert_at(cx, levels, at, one, other, &mut NoSolving, rec)?.is_equal())
}

/// The branch of a constructor: its fields, and then the equations between its
/// result indices and the indices of the scrutinee's type. It gives the
/// constructor applied to the parameters and the fields, which the scrutinee
/// is in the branch, or the equations the branch keeps when one stayed open.
fn ctor_branch<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    subject: &Subject<'r>,
    branch: &BranchData,
    entered: &mut Entered,
    rec: u32,
) -> Result<Taken<'r>, CoreError> {
    let (Value::TypeCon(type_con, applied, at), Some(ctor)) = (&subject.forced, branch.ctor) else {
        return Err(CoreError::Malformed);
    };
    let decl = *cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    // A branch of a constructor of another type, or of a type the `match` does
    // not name, is a term that cannot be.
    if decl.type_con != *type_con || subject.type_con != Some(*type_con) {
        return Err(CoreError::Malformed);
    }
    let (params_id, indices_id) = {
        let owner = cx.signature().type_con(*type_con).ok_or(CoreError::BadId)?;
        (owner.own_params, owner.own_indices)
    };
    let arity = cx.store().telescope_len(params_id) as usize;
    if applied.len() < arity {
        return Err(CoreError::Malformed);
    }
    let params: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let written = cx.store().terms(decl.own_result_indices).to_vec();
    let index_binders = cx
        .store()
        .telescope(indices_id)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if written.len() != indices.len() || index_binders.len() != indices.len() {
        return Err(CoreError::Malformed);
    }

    let binders = cx
        .store()
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // The body of a constructor's branch stands under the fields the
    // constructor declares, which is what evaluation and quoting count too, so
    // the names are for printing only: a term the checker made may give fewer,
    // and the declared name stands in (`lang.md` 2.6). More names than the
    // constructor has fields is a term that cannot be.
    if cx.store().names(branch.names).len() > binders.len() {
        return Err(CoreError::Malformed);
    }
    // The fields are read at the levels of the scrutinee's type (`lang.md`
    // 1.4).
    let base = crate::eval::former_env(cx, *type_con, *at);
    let mut env = base.extend(cx.region(), params.iter().cloned());
    let mut fields = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let class = held_at(cx, locals, subject.holder, binder.written, &ty)?;
        let level = locals.push_bound(ty);
        entered.fields.push((level, class));
        entered.marks.push(binder.written);
        let value = Value::var(level);
        env = env.push(cx.region(), value);
        fields.push(value);
    }

    // The type of an index is read at the indices before it, where the
    // telescope of the type former puts it: the scrutinee's side at the
    // scrutinee's indices, the constructor's side at its own.
    let mut scrutinee_env = base.extend(cx.region(), params.iter().cloned());
    let mut ctor_env = scrutinee_env;
    let mut queue: VecDeque<Equation> = VecDeque::with_capacity(written.len());
    for ((term, index), binder) in written.iter().zip(indices.iter()).zip(&index_binders) {
        let ctor_side = eval_at(cx, &env, *term, rec)?;
        let scrutinee_ty = eval_at(cx, &scrutinee_env, binder.ty, rec)?;
        let ctor_ty = eval_at(cx, &ctor_env, binder.ty, rec)?;
        scrutinee_env = scrutinee_env.push(cx.region(), *index);
        ctor_env = ctor_env.push(cx.region(), ctor_side);
        queue.push_back(Equation {
            scrutinee: *index,
            scrutinee_ty,
            ctor: ctor_side,
            ctor_ty,
        });
    }
    let depth = locals.depth();
    // The equations go one at a time, and two applications of one
    // constructor, or two tuples, are split into their fields here, so that
    // what the equations before an open one solved stays in force for the
    // branch, as the kernel keeps it (`lang.md` 2.6).
    let mut steps: u32 = rec;
    while let Some(equation) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if let Some(pairs) = split(cx, &equation, rec)? {
            for pair in pairs.into_iter().rev() {
                queue.push_front(pair);
            }
            continue;
        }
        let one = [crate::index_unify::Equation {
            left: equation.ctor,
            right: equation.scrutinee,
            ty: Some(equation.scrutinee_ty),
        }];
        match unify_indices_at(cx, levels, depth, subject.origin, &one, rec)? {
            Indices::Yes(_) => {}
            // An equation no rule decides stops the unification: it and the
            // ones after it are what the branch's hypotheses hold, up to the
            // first whose two sides have two types (`lang.md` 2.6).
            Indices::Open { .. } => {
                let mut kept = Vec::with_capacity(queue.len().saturating_add(1));
                for one in std::iter::once(equation).chain(queue) {
                    if !same(cx, levels, depth, &one.scrutinee_ty, &one.ctor_ty, rec)? {
                        break;
                    }
                    kept.push(one);
                }
                return Ok(Taken::Open(kept));
            }
            // The body was checked with the constructor fitting. Only a copy
            // of it with values for its keys (`lang.md` 2.15) can rule the
            // constructor out, and there the branch is never reached.
            Indices::No { .. } => return Err(CoreError::Unreachable),
        }
    }

    let mut whole = params;
    whole.extend(fields);
    Ok(Taken::Whole(Value::Ctor(ctor, cx.region().run(whole), *at)))
}

/// The equations of the fields when both sides of `equation` are one
/// constructor applied to all its fields, or two tuples of one length, each
/// side typed by its own telescope; a closed number counts as `successor` against
/// that constructor (`lang.md` 2.6). `None` for anything else, which the
/// unifier then reads whole.
fn split<'r>(
    cx: &Cx<'r>,
    equation: &Equation<'r>,
    rec: u32,
) -> Result<Option<Vec<Equation<'r>>>, CoreError> {
    let scrutinee = force_at(cx, equation.scrutinee, rec)?;
    let other = force_at(cx, equation.ctor, rec)?;
    let builtins = *cx.signature().builtins();
    match (&scrutinee, &other) {
        (Value::Ctor(one, mine, mine_levels), Value::Ctor(two, theirs, their_levels))
            if one == two =>
        {
            let Some(decl) = cx.signature().ctor(*one) else {
                return Ok(None);
            };
            let Some(owner) = cx.signature().type_con(decl.type_con) else {
                return Ok(None);
            };
            let params = cx.store().telescope_len(owner.own_params) as usize;
            let Some(binders) = cx
                .store()
                .telescope(decl.own_fields)
                .map(<[Binder]>::to_vec)
            else {
                return Ok(None);
            };
            let whole = params.saturating_add(binders.len());
            let (Some(left_fields), Some(right_fields)) =
                (mine.get(params..), theirs.get(params..))
            else {
                return Ok(None);
            };
            if mine.len() != whole || theirs.len() != whole {
                return Ok(None);
            }
            // Each side's fields stand under its own parameters.
            let envs = (
                crate::eval::former_env(cx, decl.type_con, *mine_levels)
                    .extend(cx.region(), mine.iter().take(params).cloned()),
                crate::eval::former_env(cx, decl.type_con, *their_levels)
                    .extend(cx.region(), theirs.iter().take(params).cloned()),
            );
            let binders = (binders.as_slice(), binders.as_slice());
            Ok(Some(pairs_of(
                cx,
                envs,
                binders,
                (left_fields, right_fields),
                rec,
            )?))
        }
        (Value::Tuple(_, mine), Value::Tuple(_, theirs)) if mine.len() == theirs.len() => {
            let left_ty = force_at(cx, equation.scrutinee_ty, rec)?;
            let right_ty = force_at(cx, equation.ctor_ty, rec)?;
            let (Value::TupleTy(left, _), Value::TupleTy(right, _)) = (&left_ty, &right_ty) else {
                return Ok(None);
            };
            let (Some(left_binders), Some(right_binders)) = (
                cx.store().telescope(left.telescope),
                cx.store().telescope(right.telescope),
            ) else {
                return Ok(None);
            };
            if left_binders.len() != mine.len() || right_binders.len() != theirs.len() {
                return Ok(None);
            }
            let envs = (left.env, right.env);
            let binders = (left_binders.to_vec(), right_binders.to_vec());
            let binders = (binders.0.as_slice(), binders.1.as_slice());
            Ok(Some(pairs_of(cx, envs, binders, (mine, theirs), rec)?))
        }
        (Value::Nat(number), Value::Ctor(id, args, ..))
        | (Value::Ctor(id, args, ..), Value::Nat(number))
            if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) =>
        {
            let (Some(before), Some(nat), [inner]) = (
                nat::pred(number),
                builtins.type_con(Known::PreludeNatural),
                args.as_ref(),
            ) else {
                return Ok(None);
            };
            let before = Value::Nat(cx.region().nat(before));
            let (left, right) = if matches!(scrutinee, Value::Nat(_)) {
                (before, *inner)
            } else {
                (*inner, before)
            };
            let ty = crate::make::type_con_value(cx, nat, cx.region().run(Vec::new()));
            Ok(Some(vec![Equation {
                scrutinee: left,
                scrutinee_ty: ty,
                ctor: right,
                ctor_ty: ty,
            }]))
        }
        _ => Ok(None),
    }
}

/// One equation for each pair of fields, each side typed by its own
/// telescope under its own fields before it.
fn pairs_of<'r>(
    cx: &Cx<'r>,
    (mut left_env, mut right_env): (Env<'r>, Env<'r>),
    (left_binders, right_binders): (&[Binder], &[Binder]),
    (mine, theirs): (&[Value<'r>], &[Value<'r>]),
    rec: u32,
) -> Result<Vec<Equation<'r>>, CoreError> {
    let mut pairs = Vec::with_capacity(mine.len());
    let binders = left_binders.iter().zip(right_binders);
    for ((left_binder, right_binder), (left, right)) in binders.zip(mine.iter().zip(theirs)) {
        let scrutinee_ty = eval_at(cx, &left_env, left_binder.ty, rec)?;
        let ctor_ty = eval_at(cx, &right_env, right_binder.ty, rec)?;
        left_env = left_env.push(cx.region(), *left);
        right_env = right_env.push(cx.region(), *right);
        pairs.push(Equation {
            scrutinee: *left,
            scrutinee_ty,
            ctor: *right,
            ctor_ty,
        });
    }
    Ok(pairs)
}

/// The one branch of a tuple: every field comes into scope, and the scrutinee
/// is the tuple of them. A tuple type has no index, so there is nothing to
/// unify.
fn tuple_branch<'r>(
    cx: &mut Cx<'r>,
    locals: &mut Locals<'r>,
    subject: &Subject<'r>,
    branch: &BranchData,
    entered: &mut Entered,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let Value::TupleTy(closure, _) = &subject.forced else {
        return Err(CoreError::Malformed);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // For the branch of a tuple the names are the count (`lang.md` 2.13): quoting
    // reads the body under that many binders. So they have to agree with the
    // telescope, or the body would stand in a shifted context.
    if cx.store().names(branch.names).len() != binders.len() {
        return Err(CoreError::Malformed);
    }
    let mut env = closure.env;
    let mut fields = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let class = held_at(cx, locals, subject.holder, binder.written, &ty)?;
        let level = locals.push_bound(ty);
        entered.fields.push((level, class));
        entered.marks.push(binder.written);
        let value = Value::var(level);
        env = env.push(cx.region(), value);
        fields.push(value);
    }
    // The type the tuple carries is the one typing found, as the elaborator
    // wrote it and not the forced form (`lang.md` 2.6).
    Ok(Value::Tuple(
        Lazy::ready(cx.region(), subject.written),
        cx.region().run(fields),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::integer::IntegerType;

    #[test]
    fn leaving_a_scope_puts_the_environment_back() {
        let region = crate::region::Region::new();
        let mut locals = Locals::new(&region);
        locals.push_bound(Value::integer(IntegerType::U64, 1));
        let here = locals.len();
        locals.push_bound(Value::integer(IntegerType::U64, 2));
        locals.push_defined(
            Value::integer(IntegerType::U64, 3),
            Value::integer(IntegerType::U64, 9),
        );
        assert_eq!(locals.depth(), Lvl(3));
        locals.truncate(here);
        assert_eq!(locals.depth(), Lvl(1));
        assert_eq!(locals.env().len(), 1);
        assert!(locals.ty(Lvl(1)).is_none());
        assert!(locals.definition(Lvl(2)).is_none());
        // Truncating past the end changes nothing.
        locals.truncate(9);
        assert_eq!(locals.len(), 1);
    }

    #[test]
    fn nothing_is_typed_past_the_depth_limit() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let mut locals = Locals::new(&region);
        assert_eq!(
            type_of_at(&mut cx, &mut levels, &mut locals, TermId::new(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            field_type_at(
                &cx,
                &Value::integer(IntegerType::U64, 1),
                &Value::integer(IntegerType::U64, 1),
                0,
                MAX_DEPTH
            )
            .err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_term_the_store_does_not_hold_is_an_error_and_not_a_panic() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let mut locals = Locals::new(&region);
        assert_eq!(
            type_of(&mut cx, &mut levels, &mut locals, TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
    }
}
