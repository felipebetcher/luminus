//! Evaluation: a term under an environment becomes a value, and a value
//! becomes its weak head normal form. Evaluation is structural; a call of a
//! transparent global or `Fix` unfolds, a `match` on a constructor or a `Natural`
//! literal takes its branch, a machine extern of `fixed_integers.lus` on literals
//! reduces to the value its equation names (`lang.md` 2.15), and everything
//! else is stuck.
//!
//! `eval` never unfolds a global or a `Fix`: a call of one is kept as a head
//! and a spine, and `whnf` unfolds it when its head matters. So conversion
//! can compare two calls of one function by their arguments first.

use lus_term::store::Terms;
use std::collections::BTreeMap;

use std::rc::Rc;

use lus_term::float::FloatOp;
use lus_term::ids::{ContextId, LevelId, TermId, TypeConId};
use lus_term::ids::{CtorId, DecidedId, FixId, GlobalId, Lvl, MatchId, Origin};
use lus_term::integer::{Named, Operation, Sign};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, FixKind, Form, Term, Unfold, Written};
use num_bigint::{BigInt, BigUint};

use crate::fx::FxMap;
use crate::level::{Declared, Level};
use crate::value::Few;
use crate::value::few;
use crate::value::{Closure, Elim, Env, FIRST_PLACEHOLDER, Spine};
use crate::value::{Instance, Made, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, integers};

/// How many steps one outermost `eval`, `whnf` or `conv` may take. A step is
/// a reduction (an unfolding of a global or a `Fix`, a beta step, a `match`
/// taken, a projection, a literal rule) or one comparison of `conv`.
pub const MAX_STEPS: u64 = 1_000_000;

/// How deep evaluation, conversion and typing may recurse into each other. It
/// is the core's own limit on the depth of a term.
pub const MAX_DEPTH: u32 = 10_000;

/// The depth of a walk over the terms of the store that runs no evaluation
/// and keeps its own count, against `MAX_DEPTH` as evaluation is.
///
/// # Invariants
///
/// The count only moves by [`Depth::enter`] and [`Depth::leave`], and neither
/// wraps: it saturates at both ends.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Depth(u32);

impl Depth {
    /// One step deeper. False past `MAX_DEPTH`, where the walk refuses
    /// with `Why::Limit`.
    ///
    /// # Called by
    ///
    /// The walks of [`crate::ending`] and [`crate::positivity`], which keep a [`Depth`]
    /// of their own.
    #[must_use]
    pub(crate) fn enter(&mut self) -> bool {
        self.0 = self.0.saturating_add(1);
        self.0 <= MAX_DEPTH
    }

    /// One step back up.
    pub(crate) fn leave(&mut self) {
        self.0 = self.0.saturating_sub(1);
    }
}

/// What conversion found of a pair of values, and the two values.
pub(crate) type Compared = (crate::conv::Answer, (Value, Value));

/// What `whnf` and `eval` have computed, by term and environment identity,
/// and the counters of the limits. It lives for the check of one global, but
/// for the count of variables of closures, and keeps no answer of
/// conversion past the outermost conversion that found it: a cache of
/// conversion across conversions could close a relation that is not
/// transitive.
///
/// # Invariants
///
/// An entry of `whnf` or `evals` keeps its [`Env`] beside the value, so the
/// address it is keyed by is never handed to another environment while the
/// entry lives. The count of variables of closures is never reset, not by
/// [`Cache::clear`] either, so two closures never share a variable. `heights`
/// and `held` are kept across globals, since the top level and the goal of a
/// hole do not change during a check. `kept` holds the answers of one
/// outermost conversion, by the addresses of the two values, and is emptied
/// when it ends.
#[derive(Debug, Default)]
pub struct Cache {
    /// The weak head normal form of a term under an environment, keyed by
    /// the term and the address of the environment. The environment is kept
    /// with the value, so the address cannot be reused while the entry lives.
    whnf: FxMap<(u32, usize), (Env, Value)>,
    /// The value of a call typing checked, under the environment it was
    /// checked in, keyed and kept as `whnf` is.
    evals: FxMap<(u32, usize), (Env, Value)>,
    /// The closed number a value reads as to the reading of `lang.md` 3.1,
    /// or `None`, keyed by the address of the value. The value is kept with
    /// the answer, so the address cannot be reused while the entry lives.
    pub(crate) numbers: FxMap<usize, (Value, Option<BigUint>)>,
    /// How deep the kernel has recursed.
    depth: u32,
    /// How many steps the outermost `eval`, `whnf` or `conv` running has
    /// taken.
    steps: u64,
    /// How many `eval`, `whnf`, `conv` and substitutions are running, one
    /// inside the other. The steps are counted from zero when the first one
    /// starts.
    busy: u32,
    /// How many times the kernel went one step deeper or counted a step,
    /// since it was made. It is never reset and no limit reads it: it says
    /// how much work a check was, the same on every run.
    work: u64,
    /// How many variables of closures have been handed out. It is never
    /// reset, so two closures never share one. A value typing made outlives
    /// the check of its global and the clearing of the cache: the kernel
    /// keeps it in `refinements` and `tracked_functions`, and the rules of
    /// recursion of a cycle read it beside values made under another global.
    /// Handed out again, one variable could stand for two binders, and
    /// conversion would equate what differs. So the count spans the whole
    /// program, and running out of them, at 2^31, refuses with `Why::Limit`,
    /// a limit of the compiler as the others are.
    placeholders: u32,
    /// True once the variables of closures ran out. Every step of the kernel
    /// then refuses with `Why::Limit`, since a closure could share a variable
    /// with another.
    exhausted: bool,
    /// The equalities of levels that the conversion running has found, and
    /// the pairs of marks it found to mark one term. They reach the level
    /// graph only when the conversion says yes.
    pub(crate) levels: Vec<(Level, Level, Gathered)>,
    /// How many conversions are running, one inside the other.
    pub(crate) conv_nesting: u32,
    /// The definitional height of each global asked so far: 0 for one that
    /// does not unfold, and one more than the highest global its body names
    /// for one that does. The top level does not change during a check, so
    /// it is kept across globals.
    heights: BTreeMap<GlobalId, (u32, lus_term::read_set::Kept)>,
    /// What each decided hole applied to so many arguments names of its
    /// locals, as the rule of capture reads it. The goal of a hole is
    /// closed, so it is kept across globals.
    pub(crate) held:
        BTreeMap<(DecidedId, usize), (Option<crate::typing::Held>, lus_term::read_set::Kept)>,
    /// True while conversion compares what two calls of one head unfold
    /// to, after their arguments were found to differ.
    pub(crate) arguments_differ: bool,
    /// What the outermost conversion running found of each pair of calls it
    /// compared, by the addresses of the two values and the depth, with the
    /// two values kept so that no other value takes an address while the
    /// conversion runs.
    pub(crate) kept: FxMap<(usize, usize, u32), Compared>,
    /// The place that asked for the conversion running, which the level
    /// constraints it finds name.
    pub(crate) place: Origin,
    /// The innermost term the source wrote that typing is in: where a
    /// refusal of a rule stands when the term it stopped at is one the
    /// checker made.
    pub(crate) near: Origin,
    /// For each branch being typed that refines a binding whose value
    /// computes to no constructor, innermost last: that value, and the
    /// constructor the branch takes the binding to be (`lang.md` 2.6, 2.7).
    pub(crate) bound_values: Vec<crate::bound::Bound>,
    /// True while conversion reads every value as it is: while it asks
    /// whether a value is one of `bound_values`, and while a decided hole is
    /// checked.
    pub(crate) reading_bound: bool,
    /// For each value a call that is no term gave, the call and the
    /// environment it stood under: the value is that call's under those
    /// values, and another reading of the same call under values that
    /// convert is the same value (rule 6 of `lang.md` 1.3).
    pub(crate) bound: BTreeMap<Lvl, (TermId, Env)>,
    /// What the conversion running knows of the types of the variables it
    /// compares under, from which it reads the declared type of what it
    /// skips (`lang.md` 1.5).
    pub(crate) scope: crate::conv::Scope,
    /// How many comparisons that fix the levels are running: inside one,
    /// two sorts are one only at one level, and no equality of levels is
    /// written. Cast-Reflexivity asks so (`lang.md` 1.5): it checks that two
    /// types are one, and makes no two levels one.
    pub(crate) levels_fixed: u32,
    /// The context of `i` variables whose types are not known, at `i`
    /// (`crate::claims::unknowns`). It names no global, so it is kept
    /// across globals.
    pub(crate) unknowns: Vec<crate::typing::Context>,
}

impl Cache {
    /// A cache that holds nothing.
    pub fn new() -> Self {
        Cache::default()
    }

    /// Forgets everything, when the check of a global ends, but the count of
    /// variables of closures handed out, which values kept past this still
    /// hold (see `placeholders`).
    ///
    /// # Cost
    ///
    /// Drops the entries of the value maps, the pairs conversion kept and the
    /// pending level equalities, so
    /// linear in what the check of the global kept; the counters are reset in
    /// constant time. `heights` and `held` stay.
    ///
    /// # Called by
    ///
    /// [`crate::check_rest`], [`crate::typing::check_global`],
    /// [`crate::typing::check_type_con`], [`crate::typing::check_ctor`],
    /// [`crate::order::check_orders`].
    pub fn clear(&mut self) {
        self.whnf.clear();
        self.evals.clear();
        self.numbers.clear();
        self.bound.clear();
        self.depth = 0;
        self.steps = 0;
        self.busy = 0;
        self.levels.clear();
        self.conv_nesting = 0;
        self.arguments_differ = false;
        self.kept.clear();
        self.place = Origin::CHECKER;
        self.near = Origin::CHECKER;
        self.bound_values.clear();
        self.reading_bound = false;
        self.scope = crate::conv::Scope::default();
        self.levels_fixed = 0;
    }

    /// How much work the kernel did since it was made: one for each time
    /// evaluation, conversion, substitution or typing went one step deeper,
    /// and one for each step counted against `MAX_STEPS`.
    pub fn work(&self) -> u64 {
        self.work
    }

    /// True when nothing is kept.
    pub fn is_empty(&self) -> bool {
        self.whnf.is_empty()
    }

    /// `count` variables that stand for binders inside a `Closure::Value`,
    /// the first of which is returned. They are the kernel's alone. When
    /// they run out, the next step of the kernel refuses with `Why::Limit`;
    /// `placeholders` refuses at once.
    ///
    /// # Cost
    ///
    /// Constant time: a few checked additions.
    ///
    /// # Called by
    ///
    /// [`placeholders`], `crate::typing::lam_type`,
    /// `crate::typing::type_con_type`, `crate::arith::negation`.
    pub fn placeholders(&mut self, count: u32) -> Lvl {
        let first = FIRST_PLACEHOLDER.checked_add(self.placeholders);
        let next = self.placeholders.checked_add(count);
        // The last variable handed out is `first + count - 1`, and it has to
        // be a level.
        let last = first.and_then(|first| first.checked_add(count.saturating_sub(1)));
        match (first, next, last) {
            (Some(first), Some(next), Some(_)) => {
                self.placeholders = next;
                Lvl(first)
            }
            _ => {
                self.exhausted = true;
                Lvl(u32::MAX)
            }
        }
    }
}

/// `count` variables that stand for binders inside a `Closure::Value`, the
/// first of which is returned, or `Why::Limit` when they ran out.
///
/// # Cost
///
/// Constant time, one call of [`Cache::placeholders`].
///
/// # Called by
///
/// `crate::forms::cell_type`, `crate::forms::cut_type`,
/// `crate::typing::ctor_type`, [`new_value`], `crate::size::built`.
pub fn placeholders<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    count: u32,
    at: Origin,
) -> Result<Lvl, Refusal> {
    let first = kernel.cache.placeholders(count);
    if kernel.cache.exhausted {
        return Err(kernel.refuse(at, Why::Limit));
    }
    Ok(first)
}

/// One step deeper, or `Why::Limit` past `MAX_DEPTH`. Every recursive
/// function of the kernel goes through this and `leave`, so no input can
/// exhaust the stack below that depth.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// `crate::conv::compare`, [`crate::formation`], [`crate::typing::type_of`],
/// `crate::typing::captured_paths`, [`facts`], [`eval`].
pub(crate) fn enter<S: Terms>(kernel: &mut Kernel<'_, S>, at: Origin) -> Result<(), Refusal> {
    if kernel.cache.depth >= MAX_DEPTH || kernel.cache.exhausted {
        return Err(kernel.refuse(at, Why::Limit));
    }
    kernel.cache.depth += 1;
    kernel.cache.work = kernel.cache.work.saturating_add(1);
    Ok(())
}

/// One step deeper and back up at once, for a term read off its context
/// with nothing below it: false where `enter` would refuse, which the full
/// walk then does.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// [`eval`], for a variable that its environment holds.
pub(crate) fn leaf<S: Terms>(kernel: &mut Kernel<'_, S>) -> bool {
    if kernel.cache.depth >= MAX_DEPTH || kernel.cache.exhausted {
        return false;
    }
    kernel.cache.work = kernel.cache.work.saturating_add(1);
    true
}

/// One step back up.
pub(crate) fn leave<S: Terms>(kernel: &mut Kernel<'_, S>) {
    kernel.cache.depth = kernel.cache.depth.saturating_sub(1);
}

/// The start of an `eval`, a `whnf`, a `conv` or a substitution. The first
/// one to start counts its steps from zero, and the ones it runs count
/// against the same limit.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// [`eval`], [`Substituting::value`], [`crate::conv::conv`],
/// `crate::cells::held_by_name`.
pub(crate) fn begin<S: Terms>(kernel: &mut Kernel<'_, S>) {
    if kernel.cache.busy == 0 {
        kernel.cache.steps = 0;
    }
    kernel.cache.busy = kernel.cache.busy.saturating_add(1);
}

/// The end of what `begin` started.
pub(crate) fn end<S: Terms>(kernel: &mut Kernel<'_, S>) {
    kernel.cache.busy = kernel.cache.busy.saturating_sub(1);
}

/// Counts one step against `MAX_STEPS`, or refuses with `Why::Limit` past
/// it. A program the kernel cannot finish is not one it said yes to.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// [`apply`], [`project`], [`take_apart`], [`make_ctor`],
/// `crate::conv::compare`.
pub(crate) fn step<S: Terms>(kernel: &mut Kernel<'_, S>, at: Origin) -> Result<(), Refusal> {
    kernel.cache.steps = kernel.cache.steps.saturating_add(1);
    kernel.cache.work = kernel.cache.work.saturating_add(1);
    if kernel.cache.steps > MAX_STEPS {
        return Err(kernel.refuse(at, Why::Limit));
    }
    Ok(())
}

/// The place of a term, for a refusal.
fn place<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> Origin {
    kernel.store.origin(term).unwrap_or(Origin::CHECKER)
}

// ---- evaluation ---------------------------------------------------------------

/// Evaluates `term` under `env`. A `match` with no branch for its scrutinee
/// refuses with `Why::NoBranch`, and a term past the limits with
/// `Why::Limit`.
///
/// A closed term that makes no closure reads no environment and holds
/// none, so its value is kept for the run: one value stands for every
/// evaluation of it. A term that makes a new value each time it is
/// evaluated, as a call that is no term does, is evaluated each time.
///
/// # Cost
///
/// A variable the environment holds, and a term whose value is kept, cost one
/// lookup. Any other term is evaluated once per subterm, so linear in the size
/// of the term, plus one [`apply`], [`project`] or [`take_apart`] for each
/// call, projection and `match` in it; the cost of those is theirs. The first
/// evaluation of a term also reads its facts, one walk of everything below it,
/// kept in the table `terms` of the [`Kernel`] for the run. It never unfolds a
/// global or a `Fix`: a call stays a head and a spine for [`whnf`] to unfold. A
/// term under a binder is evaluated again at each call of its closure, not once.
///
/// # Invariants
///
/// `env` holds a value for every variable the term names past its own binders,
/// else the term is [`Why::Malformed`]. Counts its steps through [`begin`] and
/// [`step`] and its depth through [`enter`]; never keeps a value that handed
/// out variables of closures.
///
/// # Mirrors
///
/// `lus_core::eval::eval_at`, the evaluation of a term, `lang.md` 2.3.
///
/// # Called by
///
/// [`crate::typing::checked_type`], `crate::typing::type_of_term`,
/// `crate::conv::matches`, `crate::conv::fixes`,
/// [`crate::statics::check_cell`].
pub fn eval<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
) -> Result<Value, Refusal> {
    let node = kernel.store.term(term);
    // A variable is the value its environment holds: one step deeper, as
    // any term is, and nothing else to keep.
    if let Some(Term::Var(ix)) = node
        && let Some(value) = env.get(ix)
        && leaf(kernel)
    {
        return Ok(value.clone());
    }
    // A closed term has one value for the run, but under the levels of a
    // mention (`lang.md` 1.4), whose sorts it reads at others, and in the
    // check of another block, whose levels are others.
    let block = kernel
        .signature
        .context_id(kernel.global)
        .map(|context| kernel.signature.block_of(context));
    let shared = match kernel.terms.get(&term) {
        _ if env.is_renamed() => false,
        Some(TermFacts {
            value: Some((made_in, value)),
            ..
        }) if *made_in == block
            && !kernel.cache.exhausted
            && lus_term::read_set::replay(&term_read(kernel, term, VALUE_READ)) =>
        {
            return Ok(value.clone());
        }
        Some(known) if lus_term::read_set::replay(&term_read(kernel, term, FACTS_READ)) => {
            known.shared()
        }
        _ => facts(kernel, term)?.shared(),
    };
    let made = kernel.cache.placeholders;
    let at = place(kernel, term);
    enter(kernel, at)?;
    begin(kernel);
    // Only a value kept for the run keeps what finding it read.
    let (value, reads) = match shared {
        true => lus_term::read_set::capture(|| eval_term(kernel, env, term, node, at)),
        false => (eval_term(kernel, env, term, node, at), None),
    };
    end(kernel);
    leave(kernel);
    if shared
        && kernel.cache.placeholders == made
        && let Ok(value) = &value
        && let Some(known) = kernel.terms.get_mut(&term)
    {
        // The value stands for every evaluation of the term for the rest
        // of the run, so which variables it mentions is found here once:
        // a later question of it is a read.
        value.reach();
        known.value = Some((block, value.clone()));
        if lus_term::read_set::on() {
            kernel.term_reads.entry(term).or_default()[VALUE_READ] = reads;
        }
    }
    value
}

/// Which of the reads kept of a term is what finding its facts read.
const FACTS_READ: usize = 0;
/// Which is what finding its value read.
const VALUE_READ: usize = 1;

/// What finding the facts or the value of `term` read, as `which` says;
/// nothing known where reads were not noted.
fn term_read<S: Terms>(
    kernel: &Kernel<'_, S>,
    term: TermId,
    which: usize,
) -> lus_term::read_set::Kept {
    kernel
        .term_reads
        .get(&term)
        .and_then(|reads| reads.get(which).copied().flatten())
}

/// How many values of calls [`eval_kept`] keeps at most.
const KEPT_CALLS: usize = 1024;

/// [`eval`], with the value of a call kept for the check of this global.
/// Typing takes the value of each argument it checked, and an argument that
/// is a call holds calls it took the value of already: evaluation meets them
/// again under the same environment, which gives the same value. A value
/// that handed out variables of closures is not kept, since evaluated again
/// it would hand out others (see `placeholders`).
///
/// # Cost
///
/// One [`eval`] and, for a call, one insert into the kept calls. When the
/// kept calls reach `KEPT_CALLS` (1024) they are all dropped at once, so an
/// insert costs at most that many drops, spread over as many inserts.
///
/// # Called by
///
/// [`crate::action::value_of`].
pub(crate) fn eval_kept<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
) -> Result<Value, Refusal> {
    let made = kernel.cache.placeholders;
    let value = eval(kernel, env, term)?;
    if kernel.cache.placeholders == made && matches!(kernel.store.term(term), Some(Term::App(..))) {
        // The calls evaluated again are those inside the argument checked
        // last, so a short list keeps them, and is cheap to clear.
        if kernel.cache.evals.len() >= KEPT_CALLS {
            kernel.cache.evals.clear();
        }
        kernel
            .cache
            .evals
            .insert((term.index(), env.address()), (env.clone(), value.clone()));
    }
    Ok(value)
}

/// What evaluation learned of a term of the store.
///
/// # Invariants
///
/// `loose` and `closes` are those of the whole term below, not of its head
/// alone. `value` is set only for a term that is `shared`, and only from an
/// evaluation that handed out no variable of closures, so it is the same at
/// every evaluation.
#[derive(Clone, Debug)]
pub(crate) struct TermFacts {
    /// One past the highest de Bruijn index the term names past its own
    /// binders: zero for a closed term.
    loose: u32,
    /// True when the term holds a function type, a function, a tuple type,
    /// a local function or a `match`: its value may hold the environment
    /// it was evaluated in.
    closes: bool,
    /// The value of a term that is `shared`, once it was evaluated to one
    /// that is the same at every evaluation, with the block whose check
    /// evaluated it: a sort it names stands at that block's levels, which
    /// another block reads at an instance (`lang.md` 1.4).
    value: Option<(Option<ContextId>, Value)>,
}

impl TermFacts {
    /// True when the value of the term is the same under any environment,
    /// and holds none.
    fn shared(&self) -> bool {
        self.loose == 0 && !self.closes
    }
}

fn eval_term<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
    node: Option<Term>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = node else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let value = match node {
        Term::Form(id) => {
            let Some(form) = store.form(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            eval_form(kernel, env, (term, form), at)?
        }
        Term::Array(elem, len) => {
            let elem = eval(kernel, env, elem)?;
            let len = eval(kernel, env, len)?;
            Value::new(ValueKind::Array(elem, len))
        }
        // `[a, b]` is the prelude's `List` of them.
        Term::List(elem, items) => {
            let elem = eval(kernel, env, elem)?;
            let (Some(nil), Some(cons)) = (
                kernel.signature.builtins().ctor(Known::PreludeListNil),
                kernel.signature.builtins().ctor(Known::PreludeListPrepend),
            ) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let mut values = Vec::with_capacity(items.len() as usize);
            for &item in store.terms(items) {
                values.push(eval(kernel, env, item)?);
            }
            let mut list = make_ctor(kernel, nil, few![elem.clone()], None, at)?;
            for item in values.into_iter().rev() {
                list = make_ctor(kernel, cons, few![elem.clone(), item, list], None, at)?;
            }
            list
        }
        // `[e; n]` is the prelude's `replicate`.
        Term::Repeat(elem, item, count) => {
            let Some(replicate) = kernel.signature.builtins().global(Known::PreludeReplicate)
            else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let elem = eval(kernel, env, elem)?;
            let item = eval(kernel, env, item)?;
            let count = eval(kernel, env, count)?;
            let head = Value::new(ValueKind::Global(replicate, Few::new(), None));
            apply(kernel, &head, vec![elem, count, item], at)?
        }
        // A `constant` is its value form: typing checked that the term computes
        // to it, and the term itself never runs (`lang.md` 2.15).
        Term::Const(_, form) => eval(kernel, env, form)?,
        // A `cast` waits, with what is applied to it, until Cast-Reflexivity drops
        // it (`lang.md` 1.5). Its proof is read by no rule, so it is not
        // evaluated.
        Term::Cast(range) => {
            let Some(parts) = cast_parts(store, range) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let from = eval(kernel, env, parts.from)?;
            let to = eval(kernel, env, parts.to)?;
            let value = eval(kernel, env, parts.value)?;
            Value::new(ValueKind::cast(from, to, value, Few::new()))
        }
        // A proof `ap` made is a proof that nothing reduces: no rule reads
        // a proof (`lang.md` 1.5).
        Term::Ap(_) => Value::new(ValueKind::proof(term, env.clone(), Few::new())),
        Term::Var(ix) => match env.get(ix) {
            Some(value) => value.clone(),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id, written) => match instance_at(kernel, env, id, written, at)? {
            None => global_value(kernel, id),
            Some(nodes) => Value::new(ValueKind::Global(id, Few::new(), Some(nodes))),
        },
        Term::TypeCon(id, written) => {
            let instance = former_instance_at(kernel, env, id, written, at)?;
            Value::new(ValueKind::TypeCon(id, Few::new(), instance))
        }
        Term::Ctor(id, written) => {
            let Some(former) = kernel.signature.ctor(id).map(|decl| decl.type_con) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let instance = former_instance_at(kernel, env, former, written, at)?;
            make_ctor(kernel, id, Few::new(), instance, at)?
        }
        Term::Meta(_) | Term::MetaIn(..) => return Err(kernel.refuse(at, Why::Meta)),
        // A sort of a mention at levels of its own stands at the level the
        // mention gives it (`lang.md` 1.4).
        Term::Sort(level, class) => {
            let at = level_in(kernel, env, level);
            Value::new(ValueKind::Sort(at, class))
        }
        Term::Pi(telescope, body, class) => Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), telescope),
            Closure::Term {
                env: env.clone(),
                term: body,
            },
            class,
        )),
        Term::Lam(telescope, body) => Value::new(ValueKind::Lam(
            Telescope::of_term(env.clone(), telescope),
            Closure::Term {
                env: env.clone(),
                term: body,
            },
        )),
        Term::App(fun, args) => {
            let key = (term.index(), env.address());
            if !kernel.cache.evals.is_empty()
                && let Some((kept, value)) = kernel.cache.evals.get(&key)
                && kept.same(env)
            {
                return Ok(value.clone());
            }
            let fun = eval(kernel, env, fun)?;
            let mut values = Few::with_capacity(args.len() as usize);
            for &arg in store.terms(args) {
                values.push(eval(kernel, env, arg)?);
            }
            // A call of an action that no equation computes gives the value
            // of this call under this environment (rule 6 of `lang.md` 1.3).
            match is_bare_action(kernel, &fun) {
                true => match machine_on_literals(kernel, &fun, &values)? {
                    Some(value) => value,
                    None => new_value_for(kernel, at, term, env)?,
                },
                false => apply(kernel, &fun, values, at)?,
            }
        }
        Term::Let(id) => {
            let Some(data) = store.let_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let value = eval(kernel, env, data.value)?;
            eval(kernel, &env.push(value), data.body)?
        }
        Term::TupleTy(telescope, class) => Value::new(ValueKind::TupleTy(
            Telescope::of_term(env.clone(), telescope),
            class,
        )),
        Term::Tuple(_, fields) => {
            let mut values = Vec::with_capacity(fields.len() as usize);
            for &field in store.terms(fields) {
                values.push(eval(kernel, env, field)?);
            }
            Value::new(ValueKind::Tuple(values.into()))
        }
        Term::Proj(base, field, _) => {
            let base = eval_taken_apart(kernel, env, base)?;
            project(kernel, &base, field, at)?
        }
        Term::Match(id) => {
            let Some(data) = store.match_data(id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let scrutinee = eval_taken_apart(kernel, env, data.scrutinee)?;
            take_apart(kernel, &scrutinee, id, env, at)?
        }
        Term::Fix(id) => Value::new(ValueKind::Fix(id, env.clone(), Few::new())),
        Term::Nat(id) => match store.nat(id) {
            Some(number) => Value::new(ValueKind::Nat(number.clone())),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        // A literal of an integer type is a value as it stands
        // (`lang.md` 2.11).
        Term::Integer(ty, bits) => integers::literal_value(ty, bits),
        Term::Str(id) => Value::new(ValueKind::Str(id)),
        Term::Decided(id) => Value::new(ValueKind::Decided(id, Few::new(), env.levels_only())),
    };
    Ok(value)
}

/// The value of `term`, which a projection or a `match` takes apart. A
/// local whose value is a call that computes is read in weak head normal
/// form, which `whnf` keeps with the value of the local: the value of a
/// binding runs once (`lang.md` 2.7), so each field read off it and each
/// `match` on it share one computation of the call. An operand of a builtin
/// that no literal rule computed is such a local in the body it unfolds
/// to: the rule computed it, and the body takes it apart on that form.
/// Elsewhere a call stays as it is until something asks for its form, so
/// that conversion can compare two calls by their arguments, and a term
/// that uses the operand whole reads the call as written (`lang.md` 3.1).
fn eval_taken_apart<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
) -> Result<Value, Refusal> {
    let value = eval(kernel, env, term)?;
    // A call of a function the checker runs is its own value form, read as
    // what it computes where its form is asked (`lang.md` 2.15).
    let checker_runs = matches!(
        value.kind(),
        ValueKind::Global(id, ..) if kernel.signature.runs_in_checker(*id)
    );
    if matches!(kernel.store.term(term), Some(Term::Var(_)))
        && !checker_runs
        && reducible(kernel, &value)
    {
        let normal = whnf(kernel, &value)?;
        // A lambda is code, and two runs of its body are not compared: a
        // call in it that is no term gives a new value at each run (rule 6
        // of `lang.md` 1.3). A record that holds one is read through the
        // call that made it, where its form is asked.
        if !holds_a_lambda(&normal) {
            return Ok(normal);
        }
    }
    Ok(value)
}

/// True when a constructor or a tuple holds a lambda among its fields.
///
/// # Cost
///
/// One look at each field: the fields are not walked.
///
/// # Called by
///
/// [`eval_taken_apart`].
fn holds_a_lambda(value: &Value) -> bool {
    let fields = match value.kind() {
        ValueKind::Ctor(_, args, ..) => args.as_slice(),
        ValueKind::Tuple(fields) => fields.as_slice(),
        _ => return false,
    };
    fields
        .iter()
        .any(|field| matches!(field.kind(), ValueKind::Lam(..)))
}

/// A built-in form of memory under `env` (`lang.md` 2.10, 2.11). A form
/// that makes or takes a token never reduces, and gives a new value each
/// time it stands, as a call that is no term does (rule 6 of 1.3).
fn eval_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    (term, form): (TermId, Form),
    at: Origin,
) -> Result<Value, Refusal> {
    Ok(match form {
        // A form that makes or takes a token gives a new value, as a call
        // that is no term does, and the same form read again under values
        // that convert gives that value again (rule 6 of `lang.md` 1.3).
        Form::Cell(_)
        | Form::End(..)
        | Form::Cut(_)
        | Form::Begin(..)
        | Form::Mend(..)
        | Form::Empty(..) => new_value_for(kernel, at, term, env)?,
        Form::Frame(cell) => Value::new(ValueKind::Frame(eval(kernel, env, cell)?)),
        Form::Field(record, field, _) => {
            Value::new(ValueKind::FieldAt(eval(kernel, env, record)?, field))
        }
        Form::Arm(cell, ctor, field) => {
            Value::new(ValueKind::ArmAt(eval(kernel, env, cell)?, ctor, field))
        }
        // A view is the address it views, and an address at the full type
        // is the address (`lang.md` 2.10).
        Form::View(place, _) | Form::At(place, _) => eval(kernel, env, place)?,
        // The record whose field is at an address is the record the address
        // of the field names (`lang.md` 2.10).
        Form::Outer(_, field, _) => {
            let field = eval(kernel, env, field)?;
            let field = whnf(kernel, &field)?;
            match field.kind() {
                ValueKind::FieldAt(record, _) | ValueKind::ArmAt(record, ..) => record.clone(),
                _ => return Err(kernel.refuse(at, Why::Malformed)),
            }
        }
        Form::Bytes(id) => Value::new(ValueKind::Bytes(id)),
        Form::Frozen(id) => Value::new(ValueKind::FrozenStr(id)),
        Form::ConstantRef(id) => Value::new(ValueKind::ConstantAt(id)),
        Form::ConstantFrozen(id) => Value::new(ValueKind::FrozenConstant(id)),
        Form::ValueRef(ty, value) => Value::new(ValueKind::ValueAt(
            eval(kernel, env, ty)?,
            eval(kernel, env, value)?,
        )),
        Form::ValueFrozen(ty, value) => Value::new(ValueKind::FrozenValue(
            eval(kernel, env, ty)?,
            eval(kernel, env, value)?,
        )),
        // A list given for an array is the list: its proof is erased
        // (`lang.md` 2.10).
        Form::Sized(list, _) => eval(kernel, env, list)?,
    })
}

/// A constructor applied to `arguments`, with `zero` read as `Natural(0)` and `successor`
/// of a literal as the next literal (`lang.md` 2.11). Each of those is a step.
///
/// # Cost
///
/// Constant: a few lookups in the builtins, and one step counted where a
/// number is made.
pub(crate) fn make_ctor<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: CtorId,
    args: Few<Value>,
    instance: Instance,
    at: Origin,
) -> Result<Value, Refusal> {
    let builtins = kernel.signature.builtins();
    if builtins.ctor(Known::PreludeNaturalZero) == Some(id) && args.is_empty() {
        step(kernel, at)?;
        return Ok(Value::new(ValueKind::Nat(BigUint::ZERO)));
    }
    if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(id)
        && let [pred] = args.as_slice()
        && let ValueKind::Nat(number) = pred.kind()
    {
        let next = number + 1u32;
        step(kernel, at)?;
        return Ok(Value::new(ValueKind::Nat(next)));
    }
    Ok(Value::new(ValueKind::Ctor(id, args, instance)))
}

/// How many parameters the type of a constructor has, and how many fields
/// the constructor has.
///
/// # Cost
///
/// Constant time: four lookups in the store and the signature.
///
/// # Mirrors
///
/// `lus_core::eval::ctor_arity`, the arity of a constructor, `lang.md` 2.4.
///
/// # Called by
///
/// [`take_apart`], [`project`], [`apply`], `crate::conv::unfold_lazily`,
/// `crate::strict::Machine::call_global`.
pub fn ctor_shape<S: Terms>(kernel: &Kernel<'_, S>, id: CtorId) -> Option<(usize, usize)> {
    let decl = kernel.signature.ctor(id)?;
    let owner = kernel.signature.type_con(decl.type_con)?;
    let params = kernel.store.telescope(owner.own_params)?.len();
    let fields = kernel.store.telescope(decl.own_fields)?.len();
    Some((params, fields))
}

/// How many parameters and indices a type former takes.
fn type_con_arity<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> Option<usize> {
    let decl = kernel.signature.type_con(id)?;
    let params = kernel.store.telescope(decl.own_params)?.len();
    let indices = kernel.store.telescope(decl.own_indices)?.len();
    Some(params + indices)
}

/// The stuck value `value` with `rest` waiting after its spine, as `apply`,
/// `project` and `take_apart` would leave it one by one; `None` when the
/// value is not stuck, is a loop with no state that a call of nothing
/// gives back as it is, or is an action about to be called, whose call is a
/// new value.
fn push_all<S: Terms>(kernel: &Kernel<'_, S>, value: &Value, rest: &[Elim]) -> Option<Value> {
    if matches!(rest.first(), Some(Elim::App(_))) && is_bare_action(kernel, value) {
        return None;
    }
    let grow = |spine: &Spine| {
        let mut spine = spine.clone();
        spine.extend(rest.iter().cloned());
        spine
    };
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => ValueKind::Var(*lvl, grow(spine)),
        ValueKind::Global(id, spine, instance) => {
            ValueKind::Global(*id, grow(spine), instance.clone())
        }
        ValueKind::Fix(id, env, spine) => {
            if spine.is_empty() && is_stateless_loop(kernel, *id) {
                return None;
            }
            ValueKind::Fix(*id, env.clone(), grow(spine))
        }
        ValueKind::Decided(id, spine, at) => ValueKind::Decided(*id, grow(spine), at.clone()),
        ValueKind::Cast(cast) => ValueKind::cast(
            cast.from.clone(),
            cast.to.clone(),
            cast.value.clone(),
            grow(&cast.spine),
        ),
        ValueKind::Proof(proof) => {
            ValueKind::proof(proof.term, proof.env.clone(), grow(&proof.spine))
        }
        _ => return None,
    };
    Some(Value::new(kind))
}

/// How many eliminations wait on the head of a stuck value.
fn spine_len(value: &Value) -> usize {
    match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, ..)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine, _) => spine.len(),
        ValueKind::Proof(proof) => proof.spine.len(),
        ValueKind::Cast(cast) => cast.spine.len(),
        _ => 0,
    }
}

/// A value with one more elimination waiting on its head, when its head is
/// stuck; `None` when the value is not stuck.
fn push_elim(value: &Value, elim: Elim) -> Option<Value> {
    let grow = move |spine: &Spine| {
        let mut grown = Few::with_capacity(spine.len().saturating_add(1));
        grown.extend_from_slice(spine);
        grown.push(elim);
        grown
    };
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => ValueKind::Var(*lvl, grow(spine)),
        ValueKind::Global(id, spine, instance) => {
            ValueKind::Global(*id, grow(spine), instance.clone())
        }
        ValueKind::Fix(id, env, spine) => ValueKind::Fix(*id, env.clone(), grow(spine)),
        ValueKind::Decided(id, spine, at) => ValueKind::Decided(*id, grow(spine), at.clone()),
        ValueKind::Cast(cast) => ValueKind::cast(
            cast.from.clone(),
            cast.to.clone(),
            cast.value.clone(),
            grow(&cast.spine),
        ),
        ValueKind::Proof(proof) => {
            ValueKind::proof(proof.term, proof.env.clone(), grow(&proof.spine))
        }
        _ => return None,
    };
    Some(Value::new(kind))
}

/// `fun` called with `arguments`. A function substitutes; a constructor or a type
/// former takes the arguments it still waits for; a stuck head keeps the
/// call in its spine.
///
/// # Cost
///
/// A function costs [`binder_count`] and one [`open`], which evaluates its body
/// or substitutes into it. A constructor or a type former copies the arguments
/// it holds and the new ones: linear in their number. A stuck head copies its
/// spine once to add the call, so linear in the length of the spine, and a
/// chain of `n` calls on one stuck head costs the square of `n`. A loop that
/// may be an action asks [`crate::action::loop_acts_at`] once.
///
/// # Mirrors
///
/// `lus_core::eval::apply_at`, the call of a value, `lang.md` 2.3.
///
/// # Called by
///
/// [`eval`], [`replay`], `crate::matching::take_apart`,
/// `crate::conv::eta`, `crate::strict::Machine::call_global`.
pub fn apply<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fun: &Value,
    args: impl Into<Few<Value>>,
    at: Origin,
) -> Result<Value, Refusal> {
    let args = args.into();
    match fun.kind() {
        ValueKind::Lam(telescope, closure) => {
            let count = binder_count(kernel, telescope, at)?;
            if count != args.len() {
                return Err(kernel.refuse(at, Why::Arity));
            }
            step(kernel, at)?;
            open(kernel, closure, &args, at)
        }
        ValueKind::Ctor(id, taken, instance) => {
            let Some((params, fields)) = ctor_shape(kernel, *id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if taken.len() + args.len() > params + fields {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let mut all = taken.clone();
            all.extend(args);
            make_ctor(kernel, *id, all, instance.clone(), at)
        }
        ValueKind::TypeCon(id, taken, instance) => {
            let Some(arity) = type_con_arity(kernel, *id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if taken.len() + args.len() > arity {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let mut all = taken.clone();
            all.extend(args);
            Ok(Value::new(ValueKind::TypeCon(*id, all, instance.clone())))
        }
        // `Array` of the prelude applied to its two arguments is the array
        // type, which has no other spelling (`lang.md` 2.10).
        ValueKind::Global(id, spine, ..)
            if spine.is_empty()
                && Some(*id) == kernel.signature.builtins().global(Known::PreludeArray)
                && args.len() == 2 =>
        {
            let mut args = args.into_iter();
            match (args.next(), args.next()) {
                (Some(elem), Some(len)) => Ok(Value::new(ValueKind::Array(elem, len))),
                _ => Err(kernel.refuse(at, Why::Arity)),
            }
        }
        // A loop with no state is its result where it is written (`lang.md`
        // 2.14), so its name called with nothing is that same result.
        ValueKind::Fix(id, _, spine)
            if args.is_empty() && spine.is_empty() && is_stateless_loop(kernel, *id) =>
        {
            Ok(fun.clone())
        }
        // A call of an action never reduces, and what it gives is a new
        // value that only its result type speaks of: two calls with the same
        // arguments are two calls (rule 6 of `lang.md` 1.3). A machine
        // extern on literals computes by its equation first: a value read
        // where the cell's content is known is that content, and reading is
        // knowing (`lang.md` 2.10, 2.15).
        _ if is_bare_action(kernel, fun) => match machine_on_literals(kernel, fun, &args)? {
            Some(value) => Ok(value),
            None => new_value(kernel, at),
        },
        // So does a loop that is an action: it is a function called where it
        // is written (`lang.md` 2.14).
        ValueKind::Fix(id, env, spine)
            if spine.is_empty() && crate::action::loop_acts_at(kernel, *id, env)? =>
        {
            new_value(kernel, at)
        }
        _ => match push_elim(fun, Elim::App(args)) {
            Some(value) => Ok(value),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
    }
}

/// The value a call of a machine extern names by its equation, where its
/// integers read as literals (`lang.md` 2.15); `None` for any other callee,
/// or where no equation applies.
///
/// # Cost
///
/// One lookup of the extern, then [`equation`], which reads each literal
/// argument once.
///
/// # Mirrors
///
/// `lus_core::eval::builtin_call`, which tries the equation of a machine
/// extern before a call stays as it is written.
///
/// # Called by
///
/// [`eval`], [`apply`].
fn machine_on_literals<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fun: &Value,
    args: &Few<Value>,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::Global(id, spine, ..) = fun.kind() else {
        return Ok(None);
    };
    if !spine.is_empty() {
        return Ok(None);
    }
    let Some(which) = machine(kernel, *id) else {
        return Ok(None);
    };
    let args: Vec<Value> = args.iter().cloned().collect();
    equation(kernel, which, *id, &args)
}

/// The value of the call `term`, which is no term, under `env`: a new
/// value only its type speaks of, which stands for that call under those
/// values. The same call read again under this very environment is the
/// same value, and conversion takes one read under values that convert as
/// the same too ([`crate::conv`]). The core reads such a binding as a
/// `Head::Bound` under its environment (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// One scan of the values kept for calls in this global, then one
/// [`new_value`] where none is the same.
///
/// # Called by
///
/// [`eval`], `crate::action::value_of`, `crate::action::bound_new_value`.
pub(crate) fn new_value_for<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    at: Origin,
    term: TermId,
    env: &Env,
) -> Result<Value, Refusal> {
    let kept = kernel
        .cache
        .bound
        .iter()
        .find(|(_, (call, under))| *call == term && under.same(env))
        .map(|(lvl, _)| *lvl);
    if let Some(lvl) = kept {
        return Ok(Value::var(lvl));
    }
    let value = new_value(kernel, at)?;
    if let ValueKind::Var(lvl, _) = value.kind() {
        kernel.cache.bound.insert(*lvl, (term, env.clone()));
    }
    Ok(value)
}

/// True when `value` is an action with nothing waiting on it: the next call
/// of it is no term (rule 6 of `lang.md` 1.3).
fn is_bare_action<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Global(id, spine, ..) if spine.is_empty() && kernel.is_action(*id)
    )
}

/// A value no other value is: a variable of the kernel's own, which no
/// context and no closure holds. It is what a call that is no term gives.
///
/// # Cost
///
/// Constant time: one [`placeholders`] and one insert into the `given` table of
/// the [`Kernel`].
///
/// # Called by
///
/// [`crate::action::value_of`], [`eval_form`], [`apply`].
pub(crate) fn new_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    at: Origin,
) -> Result<Value, Refusal> {
    let lvl = placeholders(kernel, 1, at)?;
    kernel.given.insert(lvl, None);
    Ok(Value::var(lvl))
}

/// True when the `Fix` is a loop with no binder: the term stands for the
/// loop running, not for a function.
///
/// # Called by
///
/// [`apply`], [`push_all`], [`crate::action::loop_acts_at`],
/// `crate::strict::Machine::eval`.
pub fn is_stateless_loop<S: Terms>(kernel: &Kernel<'_, S>, id: FixId) -> bool {
    kernel.store.fix_data(id).is_some_and(|data| {
        data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0
    })
}

/// The field `field` of `value`: of a tuple, of a constructor applied to its
/// fields. On a stuck head the projection waits in its spine, a cast's
/// included: `whnf` takes a projection of a constructor under a cast that
/// does not compute (`lang.md` 1.5, 2.10).
///
/// # Cost
///
/// A tuple field is a constant lookup. A constructor adds one [`ctor_shape`].
/// A stuck head copies its spine once, so linear in the spine.
///
/// # Mirrors
///
/// `lus_core::eval::project_at`, the projection of a field, `lang.md` 2.13.
///
/// # Called by
///
/// [`eval`], [`replay`], `crate::forms::Instance::of`, `crate::marks::Walk::shape`,
/// `crate::typing::proj_type`.
pub fn project<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let picked = match value.kind() {
        ValueKind::Tuple(fields) => fields.get(field as usize).cloned(),
        ValueKind::Ctor(id, args, ..) => match ctor_shape(kernel, *id) {
            Some((params, fields)) if args.len() == params + fields => {
                args.get(params + field as usize).cloned()
            }
            _ => None,
        },
        _ => {
            return match push_elim(value, Elim::Proj(field)) {
                Some(value) => Ok(value),
                None => Err(kernel.refuse(at, Why::Malformed)),
            };
        }
    };
    match picked {
        Some(value) => {
            step(kernel, at)?;
            Ok(value)
        }
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The `match` `id`, under `env`, on `scrutinee`: the branch of its
/// constructor with the fields in the environment, the `zero` or `successor`
/// branch of a literal, the branch of a tuple, or the catch-all. On a stuck
/// head the `match` waits in its spine.
///
/// # Cost
///
/// Looks for the branch by a linear scan of the branches, then extends
/// `env` with the fields and the proofs of the branch, once
/// ([`crate::matching::proofs`]), and runs one [`eval`] of the body. A stuck
/// head copies its spine once, so linear in the spine. Nothing of the other
/// branches is evaluated.
///
/// # Mirrors
///
/// `lus_core::eval::match_value`, the branch a match takes on its scrutinee,
/// `lang.md` 2.6.
///
/// # Called by
///
/// [`eval`], [`replay`].
pub fn take_apart<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scrutinee: &Value,
    id: MatchId,
    env: &Env,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(data) = store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let branches = store.branches(data.branches);
    let taken = match scrutinee.kind() {
        ValueKind::Ctor(ctor, args, ..) => {
            let Some((params, _)) = ctor_shape(kernel, *ctor) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let fields = args.get(params..).unwrap_or(&[]);
            branches
                .iter()
                .find(|branch| branch.ctor == Some(*ctor))
                .map(|branch| {
                    (
                        branch.body,
                        branch.hypotheses,
                        fields.iter().cloned().collect(),
                    )
                })
        }
        ValueKind::Nat(number) => {
            let builtins = kernel.signature.builtins();
            let (ctor, fields) = if *number == BigUint::ZERO {
                (builtins.ctor(Known::PreludeNaturalZero), Few::new())
            } else {
                let pred = number - 1u32;
                (
                    builtins.ctor(Known::PreludeNaturalSuccessor),
                    few![Value::new(ValueKind::Nat(pred))],
                )
            };
            branches
                .iter()
                .find(|branch| ctor.is_some() && branch.ctor == ctor)
                .map(|branch| (branch.body, branch.hypotheses, fields))
        }
        ValueKind::Tuple(fields) => branches
            .iter()
            .find(|branch| branch.ctor.is_none())
            .map(|branch| (branch.body, branch.hypotheses, fields.clone())),
        // A proof that is no constructor, or a value of a type of one
        // constructor with no field, is taken as that constructor where its
        // indices convert with the constructor's (`lang.md` 1.5, 2.3, 2.6):
        // which proof, or which value of one value, stands is never read.
        // A constructor under a cast is taken apart as that constructor of
        // the type it is cast to, its fields cast there, whatever the
        // indices: the branch is the value of the `match` (`lang.md` 1.5).
        _ => {
            let under_cast = match scrutinee.kind() {
                ValueKind::Cast(cast) if cast.spine.is_empty() => {
                    cast_fields(kernel, &cast.from, &cast.to, &cast.value)?
                }
                _ => None,
            };
            let taken = match under_cast {
                Some((ctor, fields)) => Some((ctor, fields.into())),
                None => taken_by_indices(kernel, &data, scrutinee, env, at)?,
            };
            let Some((ctor, fields)) = taken else {
                return match push_elim(scrutinee, Elim::Match(id, env.clone())) {
                    Some(value) => Ok(value),
                    None => Err(kernel.refuse(at, Why::Malformed)),
                };
            };
            branches
                .iter()
                .find(|branch| branch.ctor == Some(ctor))
                .map(|branch| (branch.body, branch.hypotheses, fields))
        }
    };
    run_branch(kernel, &data, taken, env, at)
}

/// The `match` `id`, under `env`, on the constructor `ctor` of the fields
/// `fields`: its branch, or the catch-all where it has none (`lang.md` 2.6).
///
/// # Cost
///
/// As [`take_apart`] once it found the constructor.
pub(crate) fn take_ctor<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (id, env): (MatchId, &Env),
    ctor: CtorId,
    fields: Few<Value>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(data) = store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let taken = store
        .branches(data.branches)
        .iter()
        .find(|branch| branch.ctor == Some(ctor))
        .map(|branch| (branch.body, branch.hypotheses, fields));
    run_branch(kernel, &data, taken, env, at)
}

/// The body of the branch `taken` of the `match` `data`, with its fields and
/// then its hypotheses in the environment; the catch-all where no branch
/// was taken.
fn run_branch<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    data: &lus_term::term::MatchData,
    taken: Option<(TermId, lus_term::ids::TelescopeId, Few<Value>)>,
    env: &Env,
    at: Origin,
) -> Result<Value, Refusal> {
    match (taken, data.default) {
        (Some((body, hypotheses, fields)), _) => {
            step(kernel, at)?;
            // The body stands under the fields and then the hypotheses of
            // its branch (`lang.md` 2.6).
            let env = env.extend(&fields);
            let proofs = crate::matching::proofs(kernel, &env, hypotheses, at)?;
            eval(kernel, &env.extend(&proofs), body)
        }
        (None, Some(default)) => {
            step(kernel, at)?;
            eval(kernel, env, default)
        }
        (None, None) => Err(kernel.refuse_at(data.scrutinee, Why::NoBranch)),
    }
}

/// The constructor and the fields a `match` takes its scrutinee as by the
/// indices of the type it holds ([`by_indices`]), where each index converts
/// with the one the constructor gives, no two levels made one. `None` where
/// an index does not convert, and the `match` waits.
///
/// # Cost
///
/// One [`by_indices`], and one [`crate::conv::conv_fixed`] for each index.
pub(crate) fn taken_by_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    data: &lus_term::term::MatchData,
    scrutinee: &Value,
    env: &Env,
    at: Origin,
) -> Result<Option<(CtorId, Few<Value>)>, Refusal> {
    let Some(found) = by_indices(kernel, data, scrutinee, env, at)? else {
        return Ok(None);
    };
    for (index, given) in &found.pairs {
        let depth = index.reach().join_end(given.reach());
        if !crate::conv::conv_fixed(kernel, depth, index, given)? {
            return Ok(None);
        }
    }
    Ok(Some((found.ctor, found.fields)))
}

/// What [`by_indices`] reads off a `match`: the one constructor of the type
/// its scrutinee was checked at, the projections of the scrutinee as its
/// fields, and each index of that type beside the one the constructor
/// gives at the fields.
pub(crate) struct ByIndices {
    /// The one constructor of the type.
    pub ctor: CtorId,
    /// The fields of the scrutinee, as its projections.
    pub fields: Few<Value>,
    /// Each index of the type, and the one the constructor gives there.
    pub pairs: Vec<(Value, Value)>,
}

/// The parts a `match` is taken by its indices with (`lang.md` 1.5, 2.3):
/// a `match` on a value of a type of one constructor, where the type is a
/// claim or the constructor has no field, is that constructor's branch
/// once the indices of the type it holds, `of`, convert with those the
/// constructor gives at the projections of the scrutinee. Which proof, or
/// which value of one value, stands is never read. `None` where the
/// `match` holds no type, or its type has more than one constructor, or one
/// of fields and is no claim.
///
/// # Cost
///
/// One evaluation and one `whnf` of `of`, one projection of the scrutinee
/// for each field, and one evaluation of each result index of the
/// constructor.
pub(crate) fn by_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    data: &lus_term::term::MatchData,
    scrutinee: &Value,
    env: &Env,
    at: Origin,
) -> Result<Option<ByIndices>, Refusal> {
    let (Some(of), Some(type_con)) = (data.of, data.type_con) else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(type_con) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let [ctor] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let (ctor, claim) = (*ctor, decl.claim);
    let Some((params, count)) = ctor_shape(kernel, ctor) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // The fields of a value that is no proof are data: only a constructor
    // with none is all there is of its type.
    if !claim && count != 0 {
        return Ok(None);
    }
    let of = eval(kernel, env, of)?;
    let of = whnf(kernel, &of)?;
    // The constructor gives its indices at the instance of the type
    // (`lang.md` 1.4).
    let ValueKind::TypeCon(id, args, instance) = of.kind() else {
        return Ok(None);
    };
    if *id != type_con {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let (Some(params), Some(indices)) = (args.get(..params), args.get(params..)) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut fields = Few::with_capacity(count);
    for number in 0..count {
        let number = u32::try_from(number).map_err(|_| kernel.refuse(at, Why::Limit))?;
        fields.push(project(kernel, scrutinee, number, at)?);
    }
    let fixed = crate::matching::result_indices(kernel, ctor, instance, params, &fields)?;
    if fixed.len() != indices.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let pairs = indices.iter().cloned().zip(fixed).collect();
    Ok(Some(ByIndices {
        ctor,
        fields,
        pairs,
    }))
}

/// `value`, stuck, with only the first `len` eliminations of its spine;
/// `None` where it is not stuck.
///
/// # Cost
///
/// One copy of the first `len` eliminations of the spine, and one clone of what
/// the value shares: linear in `len`.
pub(crate) fn spine_prefix(value: &Value, len: usize) -> Option<Value> {
    let cut = |spine: &Spine| -> Spine {
        let mut kept = Few::with_capacity(len);
        kept.extend_from_slice(spine.get(..len).unwrap_or_default());
        kept
    };
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => ValueKind::Var(*lvl, cut(spine)),
        ValueKind::Global(id, spine, instance) => {
            ValueKind::Global(*id, cut(spine), instance.clone())
        }
        ValueKind::Fix(id, env, spine) => ValueKind::Fix(*id, env.clone(), cut(spine)),
        ValueKind::Decided(id, spine, env) => ValueKind::Decided(*id, cut(spine), env.clone()),
        ValueKind::Cast(cast) => ValueKind::cast(
            cast.from.clone(),
            cast.to.clone(),
            cast.value.clone(),
            cut(&cast.spine),
        ),
        ValueKind::Proof(proof) => {
            ValueKind::proof(proof.term, proof.env.clone(), cut(&proof.spine))
        }
        _ => return None,
    };
    Some(Value::new(kind))
}

/// What `cast(from, to, _, value)` computes to on the structure of its two
/// types, in weak head normal form, where they do not convert (`lang.md`
/// 1.5). Between two function types of one kind and as many binders, it is
/// the function that casts each argument back and the result forward.
/// Between two applications of one `type`, on a constructor, it is that
/// constructor at the other parameters with each field cast to its type
/// there, where the indices it then fixes convert with the other ones.
/// `None` for any other cast, which waits. No proof is built: no rule reads
/// one.
///
/// # Cost
///
/// For two function types, one evaluation of each binder type and of the two
/// results under fresh variables. For a constructor, one `whnf` of the value,
/// one evaluation of each field type at the two parameters, and one
/// [`crate::conv::conv`] for each index.
fn cast_step<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    from: &Value,
    to: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let at = Origin::CHECKER;
    match (from.kind(), to.kind()) {
        (ValueKind::Pi(one, result, kind), ValueKind::Pi(other, other_result, other_kind)) => {
            // Evaluation knows no types of the variables: their classes say
            // nothing, and a kind read without them holds at every instance.
            let depth = from.reach().join_end(to.reach());
            let cx = crate::claims::unknowns(kernel, depth);
            if kind != other_kind
                && !crate::conv::one_kind(kernel, &cx, (from, *kind), (to, *other_kind))
            {
                return Ok(None);
            }
            let count = binder_count(kernel, other, at)?;
            if binder_count(kernel, one, at)? != count {
                return Ok(None);
            }
            let number = u32::try_from(count).map_err(|_| kernel.refuse(at, Why::Limit))?;
            let first = placeholders(kernel, number, at)?;
            let given = fresh(first, count);
            let (list, other_list) = (binders(kernel, one, at)?, binders(kernel, other, at)?);
            let mut back: Vec<Value> = Vec::with_capacity(count);
            for (place, (binder, other_binder)) in list.iter().zip(&other_list).enumerate() {
                let theirs = binder_type(
                    kernel,
                    other,
                    other_binder,
                    given.get(..place).unwrap_or(&[]),
                )?;
                let mine = binder_type(kernel, one, binder, &back)?;
                let Some(arg) = given.get(place) else {
                    return Err(kernel.refuse(at, Why::Malformed));
                };
                back.push(Value::new(ValueKind::cast(
                    theirs,
                    mine,
                    arg.clone(),
                    Few::new(),
                )));
            }
            let source = open(kernel, result, &back, at)?;
            let target = open(kernel, other_result, &given, at)?;
            let called = apply(kernel, value, back, at)?;
            let body = Value::new(ValueKind::cast(source, target, called, Few::new()));
            Ok(Some(Value::new(ValueKind::Lam(
                other.clone(),
                Closure::Value {
                    first,
                    count: number,
                    value: body,
                },
            ))))
        }
        (
            ValueKind::TypeCon(id, args, ..),
            ValueKind::TypeCon(other_id, other_args, other_instance),
        ) if id == other_id => {
            let value = whnf(kernel, value)?;
            let ValueKind::Ctor(ctor, ctor_args, ..) = value.kind() else {
                return Ok(None);
            };
            let (Some(decl), Some(owner)) =
                (kernel.signature.ctor(*ctor), kernel.signature.type_con(*id))
            else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let (fields_of, params) = (
                decl.own_fields,
                kernel.store.telescope_len(owner.own_params) as usize,
            );
            let (Some(mine), Some(theirs), Some(fields)) = (
                args.get(..params),
                other_args.get(..params),
                ctor_args.get(params..),
            ) else {
                return Ok(None);
            };
            let source = Telescope::of_term(Env::new().extend(mine), fields_of);
            let target = Telescope::of_term(Env::new().extend(theirs), fields_of);
            let list = binders(kernel, &source, at)?;
            if list.len() != fields.len() {
                return Ok(None);
            }
            let mut cast_fields: Vec<Value> = Vec::with_capacity(fields.len());
            for (place, binder) in list.iter().enumerate() {
                let field_ty =
                    binder_type(kernel, &source, binder, fields.get(..place).unwrap_or(&[]))?;
                let other_ty = binder_type(kernel, &target, binder, &cast_fields)?;
                let Some(field) = fields.get(place) else {
                    return Err(kernel.refuse(at, Why::Malformed));
                };
                cast_fields.push(Value::new(ValueKind::cast(
                    field_ty,
                    other_ty,
                    field.clone(),
                    Few::new(),
                )));
            }
            let fixed = crate::matching::result_indices(
                kernel,
                *ctor,
                other_instance,
                theirs,
                &cast_fields,
            )?;
            let wanted = other_args.get(params..).unwrap_or(&[]);
            if fixed.len() != wanted.len() {
                return Ok(None);
            }
            for (index, given) in fixed.iter().zip(wanted) {
                let depth = index.reach().join_end(given.reach());
                if !crate::conv::conv_fixed(kernel, depth, index, given)? {
                    return Ok(None);
                }
            }
            let mut all: Few<Value> = theirs.iter().cloned().collect();
            all.extend(cast_fields);
            make_ctor(kernel, *ctor, all, None, at).map(Some)
        }
        // A tuple between two tuple types of one length is the tuple of its
        // fields, each cast to its type there.
        (ValueKind::TupleTy(one, _), ValueKind::TupleTy(other, _)) => {
            if crate::forms::is_some_type(kernel, one)?
                != crate::forms::is_some_type(kernel, other)?
            {
                return Ok(None);
            }
            let (list, other_list) = (binders(kernel, one, at)?, binders(kernel, other, at)?);
            if list.len() != other_list.len() {
                return Ok(None);
            }
            let value = whnf(kernel, value)?;
            let fields: Vec<Value> = match value.kind() {
                ValueKind::Tuple(fields) if fields.len() == list.len() => fields.to_vec(),
                _ => return Ok(None),
            };
            Ok(Some(Value::new(ValueKind::Tuple(
                cast_each(kernel, (one, &list), (other, &other_list), &fields)?.into(),
            ))))
        }
        _ => Ok(None),
    }
}

/// Each of `fields`, of the binders `from`, cast to the binder of `to` at
/// the same place: from its type at the fields before it to its type at
/// the cast fields before it (`lang.md` 1.5).
fn cast_each<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (from, list): (&Telescope, &[Binder]),
    (to, other_list): (&Telescope, &[Binder]),
    fields: &[Value],
) -> Result<Vec<Value>, Refusal> {
    let mut cast_fields: Vec<Value> = Vec::with_capacity(fields.len());
    for (place, (binder, other_binder)) in list.iter().zip(other_list).enumerate() {
        let field_ty = binder_type(kernel, from, binder, fields.get(..place).unwrap_or(&[]))?;
        let other_ty = binder_type(kernel, to, other_binder, &cast_fields)?;
        let Some(field) = fields.get(place) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        cast_fields.push(Value::new(ValueKind::cast(
            field_ty,
            other_ty,
            field.clone(),
            Few::new(),
        )));
    }
    Ok(cast_fields)
}

/// The fields a constructor under a cast has as a value of the type it is
/// cast to: `value` at the parameters of `to`, each field cast to its type
/// there, whatever the indices (`lang.md` 1.5). `None` where `value` is no
/// constructor or the two types are not applications of its type.
///
/// # Cost
///
/// Three `whnf`s, of the two types and the value, and for each field two
/// evaluations of its type, at the two parameters.
///
/// # Called by
///
/// [`take_apart`], [`cast_computed`].
pub(crate) fn cast_fields<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    from: &Value,
    to: &Value,
    value: &Value,
) -> Result<Option<(CtorId, Vec<Value>)>, Refusal> {
    let from = whnf(kernel, from)?;
    let to = whnf(kernel, to)?;
    let value = whnf(kernel, value)?;
    let (
        ValueKind::TypeCon(id, args, ..),
        ValueKind::TypeCon(other_id, other_args, ..),
        ValueKind::Ctor(ctor, ctor_args, ..),
    ) = (from.kind(), to.kind(), value.kind())
    else {
        return Ok(None);
    };
    let (Some(decl), Some(owner)) = (kernel.signature.ctor(*ctor), kernel.signature.type_con(*id))
    else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if id != other_id || decl.type_con != *id {
        return Ok(None);
    }
    let params = kernel.store.telescope_len(owner.own_params) as usize;
    let (Some(mine), Some(theirs), Some(fields)) = (
        args.get(..params),
        other_args.get(..params),
        ctor_args.get(params..),
    ) else {
        return Ok(None);
    };
    let source = Telescope::of_term(Env::new().extend(mine), decl.own_fields);
    let target = Telescope::of_term(Env::new().extend(theirs), decl.own_fields);
    let list = binders(kernel, &source, Origin::CHECKER)?;
    if list.len() != fields.len() {
        return Ok(None);
    }
    let cast = cast_each(kernel, (&source, &list), (&target, &list), fields)?;
    Ok(Some((*ctor, cast)))
}

/// What `cast(from, to, _, value)` with `spine` waiting on it computes to,
/// where Cast-Reflexivity does not drop it, its two types in weak head
/// normal form (`lang.md` 1.5). A cast that computes on the structure of its
/// two types gives what it computes to, and the spine runs on that. On a
/// constructor whose indices the cast does not fix, a projection is the field
/// cast along the cast, and a `match` takes the branch of the constructor
/// with its fields cast so, whatever the indices the cast gives it (`lang.md`
/// 1.5, 2.6, 2.10). `None` where none applies, and the cast waits.
///
/// # Cost
///
/// One [`cast_step`]; where it does not compute and a projection or a `match`
/// waits, one [`cast_fields`], and then the elimination and the rest of the
/// spine, as [`replay`] runs them.
///
/// # Called by
///
/// [`step_at_head`], `crate::conv::casts`.
pub(crate) fn cast_computed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (from, to): (&Value, &Value),
    value: &Value,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    if let Some(computed) = cast_step(kernel, from, to, value)? {
        return replay(kernel, computed, spine, Origin::CHECKER).map(Some);
    }
    let Some((first, rest)) = spine.split_first() else {
        return Ok(None);
    };
    if matches!(first, Elim::App(_)) {
        return Ok(None);
    }
    let Some((ctor, fields)) = cast_fields(kernel, from, to, value)? else {
        return Ok(None);
    };
    let taken = match first {
        Elim::Proj(field) => {
            let Some(picked) = fields.get(*field as usize).cloned() else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            step(kernel, Origin::CHECKER)?;
            picked
        }
        Elim::Match(id, env) => {
            take_ctor(kernel, (*id, env), ctor, fields.into(), Origin::CHECKER)?
        }
        Elim::App(_) => return Ok(None),
    };
    replay(kernel, taken, rest, Origin::CHECKER).map(Some)
}

/// The four parts of a `cast`, by the run of terms that holds them: the
/// type it is from, the type it is to, the proof and the value. `None`
/// where the run holds another number of terms.
///
/// # Cost
///
/// Constant time: one slice of the store.
pub(crate) fn cast_parts<S: Terms>(
    store: &S,
    range: lus_term::term::Range<TermId>,
) -> Option<lus_term::term::CastData> {
    match *store.terms(range) {
        [from, to, eq, value] => Some(lus_term::term::CastData {
            from,
            to,
            eq,
            value,
        }),
        _ => None,
    }
}

/// Runs the eliminations of a spine on a value, first one first.
///
/// # Cost
///
/// One [`apply`], [`project`] or [`take_apart`] per elimination, and before
/// each a check by [`push_all`] whether the head is stuck, which then copies the
/// rest of the spine once and stops. So linear in the length of the spine,
/// plus the cost of each elimination it runs.
///
/// # Called by
///
/// [`subst_kind`], [`unfold_global`], [`unfold_fix`], [`machine_rule`],
/// [`literal_rule`], [`layout_rule`], [`repeat_rule`].
pub fn replay<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: Value,
    spine: &[Elim],
    at: Origin,
) -> Result<Value, Refusal> {
    let mut value = value;
    for (number, elim) in spine.iter().enumerate() {
        // On a stuck head every elimination waits in its spine, so the rest
        // is added at once and the spine is copied once.
        if let Some(stuck) = push_all(kernel, &value, spine.get(number..).unwrap_or(&[])) {
            return Ok(stuck);
        }
        value = match elim {
            Elim::App(args) => apply(kernel, &value, args.clone(), at)?,
            Elim::Proj(field) => project(kernel, &value, *field, at)?,
            Elim::Match(id, env) => take_apart(kernel, &value, *id, env, at)?,
        };
    }
    Ok(value)
}

// ---- telescopes and closures --------------------------------------------------

/// The binders of a telescope, its second part included. A constructor's
/// copies of its type's parameters are erased and implicit (`lang.md` 2.3).
///
/// # Cost
///
/// Clones the list of binders on every call, so linear in the number of
/// binders. [`binder_count`] says the length without making the list.
///
/// # Called by
///
/// `crate::conv::telescopes`, `crate::forms::record_of`,
/// `crate::typing::tuple_type`, `crate::typing::proj_type`,
/// `crate::strict::Machine::apply`.
pub fn binders<S: Terms>(
    kernel: &Kernel<'_, S>,
    telescope: &Telescope,
    at: Origin,
) -> Result<Vec<Binder>, Refusal> {
    if let Some(made) = &telescope.made {
        return Ok(made.binders.clone());
    }
    let store = kernel.store;
    let Some(first) = store.telescope(telescope.id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut all = first.to_vec();
    if telescope.implicit_first {
        for binder in &mut all {
            binder.written = Written::Ghost;
            binder.role = lus_term::term::Role::Implicit;
        }
    }
    if let Some(rest) = telescope.rest {
        let Some(rest) = store.telescope(rest) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        all.extend_from_slice(rest);
    }
    Ok(all)
}

/// The declared type of the global `id`, evaluated. The type is closed and
/// the signature never changes, so it is evaluated once for the run and the
/// same value is given at every mention.
///
/// # Cost
///
/// The first mention of a global costs one [`eval`] of its type; every
/// other is one lookup and a clone of the value. The table of kept types is
/// as long as the highest global asked.
///
/// # Called by
///
/// [`crate::typing::global_type`], [`crate::typing::checked_type`],
/// [`crate::class::waiting_match`], `crate::order::key_levels`.
pub fn declared_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    at: Origin,
) -> Result<Value, Refusal> {
    // Each mention of a declaration whose every mention stands at levels of
    // its own reads its type at new ones, so that type is never kept.
    if let Some(env) = mention(kernel, Declared::Global(id), at) {
        let Some(decl) = kernel.signature.global(id).copied() else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        return eval(kernel, &env, decl.ty);
    }
    let index = id.index() as usize;
    if let Some(Some((known, reads))) = kernel.declared_types.get(index)
        && lus_term::read_set::replay(reads)
    {
        return Ok(known.clone());
    }
    let (ty, reads) = lus_term::read_set::capture(|| {
        let Some(decl) = kernel.signature.global(id).copied() else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        eval(kernel, &Env::new(), decl.ty)
    });
    let ty = ty?;
    if kernel.declared_types.len() <= index {
        kernel.declared_types.resize(index.saturating_add(1), None);
    }
    kernel.declared_types[index] = Some((ty.clone(), reads));
    Ok(ty)
}

/// What a pair of levels a conversion gathered asks of the level graph.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Gathered {
    /// The two levels are one.
    Equal,
    /// The two levels mark two mentions found to be one term: each inner
    /// level read at one is the one read at the other, and the two marks
    /// stay two levels (`lang.md` 1.4).
    Marks,
}

/// The environment a mention of `declared` at `at` reads its type under: new
/// nodes for its free levels, under its scheme, where every mention of it
/// stands at levels of its own (`lang.md` 1.4); `None` where it has no
/// scheme and its levels are read as they are.
///
/// # Cost
///
/// A lookup, and with a scheme one [`crate::level::Graph::mention`].
///
/// # Called by
///
/// [`declared_type`], `crate::typing::type_con_type`,
/// `crate::typing::ctor_type`.
pub(crate) fn mention<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    declared: Declared,
    at: Origin,
) -> Option<Env> {
    let context = match declared {
        Declared::Global(id) => kernel.signature.context_id(id)?,
        Declared::Former(id) => kernel.signature.former_context_id(id)?,
    };
    // Inside its block a mention stands at the block's own levels.
    if kernel
        .signature
        .context_id(kernel.global)
        .is_some_and(|here| kernel.signature.same_block(here, context))
    {
        return None;
    }
    let signature = kernel.signature;
    let scheme = signature.context(context)?;
    if scheme.levels.is_empty() {
        return None;
    }
    let global = kernel.global;
    let renaming = kernel.levels.mention(context, scheme, global, at);
    let inner = marked_at(kernel, context, &renaming);
    if let Some((_, node)) = inner {
        kernel.levels.note_mark_node(node);
    }
    Some(Env::renamed_at(renaming, inner))
}

/// The nodes a mention that writes no instance stands at, read where no
/// renaming applies: outside the block of `context`, a new node for each
/// level of the context under its constraints (`lang.md` 1.4); inside it,
/// or where the context has no level, `None`, the block's own levels.
///
/// # Cost
///
/// A lookup, and outside the block one [`crate::level::Graph::mention`].
fn fresh_outside<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    context: Option<lus_term::ids::ContextId>,
    at: Origin,
) -> Instance {
    let context = context?;
    if kernel
        .signature
        .context_id(kernel.global)
        .is_some_and(|here| kernel.signature.same_block(here, context))
    {
        return None;
    }
    let signature = kernel.signature;
    let scheme = signature.context(context)?;
    if scheme.levels.is_empty() {
        return None;
    }
    let global = kernel.global;
    let renaming = kernel.levels.mention(context, scheme, global, at);
    Some(Rc::new(
        scheme
            .levels
            .iter()
            .filter_map(|level| renaming.get(level).copied())
            .collect(),
    ))
}

/// The inner levels of the context of the global `id`, as declared.
///
/// # Cost
///
/// A lookup; the first read of a context builds them once.
pub(crate) fn within_of<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: GlobalId,
) -> Option<Rc<crate::level::Within>> {
    let context = kernel.signature.context_id(id)?;
    kernel.levels.within(kernel.signature, context)
}

/// The nodes a mention of `id` whose instance writes the sorts `written`
/// stands at, read under `env` (`lang.md` 1.4). An empty instance is the
/// global at its own levels, which `env` may rename too: a mention of a
/// definition in its own body, read at an instance of it. `None` where
/// nothing is renamed.
///
/// # Cost
///
/// Nothing for an empty instance read under no renaming. Otherwise a read
/// of each sort, or of each own level, and a lookup of each in `env`.
fn instance_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    id: GlobalId,
    written: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Instance, Refusal> {
    let instance = written_instance_at(kernel, env, id, written, at)?;
    // The node at the place of the mark marks this mention (`lang.md` 1.4).
    if let Some(nodes) = &instance
        && let Some(mark) = within_of(kernel, id).and_then(|within| within.mark)
        && let Some(place) = places(kernel, id).and_then(|own| own.binary_search(&mark).ok())
        && let Some(&node) = nodes.get(place)
    {
        kernel.levels.note_mark_node(node);
    }
    Ok(instance)
}

/// The nodes a mention of `id` at `instance` stands at (`lang.md` 1.4): its
/// instance where it has one. A mention with none that the kernel built,
/// outside the block of `id`, stands at new nodes under the context of the
/// block, as one the checker wrote with an empty instance does; inside the
/// block it stands at the block's own levels.
///
/// # Cost
///
/// A clone of the instance; with none, as [`fresh_outside`].
pub(crate) fn standing<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    instance: &Instance,
) -> Instance {
    if instance.is_some() {
        return instance.clone();
    }
    // A mention the kernel built stands at the term the source wrote around it.
    let near = kernel.cache.near;
    let fresh = fresh_outside(kernel, kernel.signature.context_id(id), near);
    if let Some(nodes) = &fresh
        && let Some(mark) = within_of(kernel, id).and_then(|within| within.mark)
        && let Some(place) = places(kernel, id).and_then(|own| own.binary_search(&mark).ok())
        && let Some(&node) = nodes.get(place)
    {
        kernel.levels.note_mark_node(node);
    }
    fresh
}

/// [`instance_at`], before its mark is noted.
fn written_instance_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    id: GlobalId,
    written: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Instance, Refusal> {
    let store = kernel.store;
    if written.is_empty() {
        if !env.is_renamed() {
            return Ok(fresh_outside(kernel, kernel.signature.context_id(id), at));
        }
        let Some(own) = places(kernel, id) else {
            return Ok(None);
        };
        // A mention of another block read under a renaming of this one's
        // levels stands at new nodes, as it does where nothing is renamed.
        if !reads_block(kernel, env, &own) {
            return Ok(fresh_outside(kernel, kernel.signature.context_id(id), at));
        }
        let nodes: Vec<Level> = own
            .iter()
            .map(|&level| level_in(kernel, env, level))
            .collect();
        return Ok(Some(Rc::new(nodes)));
    }
    let mut nodes = Vec::with_capacity(written.len() as usize);
    for &sort in store.terms(written) {
        let Some(Term::Sort(level, _)) = store.term(sort) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        nodes.push(level_in(kernel, env, level));
    }
    Ok(Some(Rc::new(nodes)))
}

/// True where `env` reads the block whose member writes the levels `own`:
/// it renames one of them, or reads one as an inner level of the member it
/// reads (`lang.md` 1.4). A mention with no instance inside a member read so
/// is a mention of the block at the levels it is read at.
///
/// # Cost
///
/// A lookup of each level in the renaming and in the inner levels.
fn reads_block<S: Terms>(kernel: &Kernel<'_, S>, env: &Env, own: &[LevelId]) -> bool {
    let Some(renaming) = env.levels() else {
        return false;
    };
    let within = renaming
        .inner
        .and_then(|(context, _)| kernel.levels.within(kernel.signature, context));
    own.iter().any(|level| {
        renaming.own.contains_key(level)
            || within
                .as_ref()
                .is_some_and(|within| within.inner.contains(level))
    })
}

/// The nodes a mention of the former `id`, or of one of its constructors,
/// stands at, read under `env` (`lang.md` 1.4): the sorts it writes, one for
/// each place of the scheme the checker read of the former, or `None` where
/// it writes none, but where `env` reads the former's own declaration at an
/// instance.
///
/// # Cost
///
/// As [`instance_at`].
pub(crate) fn former_instance_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    id: TypeConId,
    written: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Instance, Refusal> {
    let store = kernel.store;
    let places = former_places(kernel, id);
    if written.is_empty() {
        if !env.is_renamed() {
            let context = kernel.signature.former_context_id(id);
            return Ok(fresh_outside(kernel, context, at));
        }
        let Some(own) = places else {
            return Ok(None);
        };
        if !reads_block(kernel, env, &own) {
            let context = kernel.signature.former_context_id(id);
            return Ok(fresh_outside(kernel, context, at));
        }
        let nodes: Vec<Level> = own
            .iter()
            .map(|&level| level_in(kernel, env, level))
            .collect();
        return Ok(Some(Rc::new(nodes)));
    }
    if places
        .as_ref()
        .is_none_or(|own| own.len() != written.len() as usize)
    {
        return Err(kernel.refuse(at, Why::Instance));
    }
    let mut nodes = Vec::with_capacity(written.len() as usize);
    for &sort in store.terms(written) {
        let Some(Term::Sort(level, _)) = store.term(sort) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        nodes.push(level_in(kernel, env, level));
    }
    // The node at the place of the mark marks this mention (`lang.md` 1.4).
    if let Some(mark) = former_mark(kernel, id)
        && let Some(place) = places.and_then(|own| own.binary_search(&mark).ok())
        && let Some(&node) = nodes.get(place)
    {
        kernel.levels.note_mark_node(node);
    }
    Ok(Some(Rc::new(nodes)))
}

/// The mark of the scheme of the former `id`, where it has inner levels:
/// that of the global of its statement (`lang.md` 1.4).
fn former_mark<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> Option<LevelId> {
    let global = kernel.signature.former_global(id)?;
    within_of(kernel, global)?.mark
}

/// The context of the former `id` and the node its mark stands at under
/// `renaming`, where it has inner levels (`lang.md` 1.4).
fn former_marked_at<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: TypeConId,
    renaming: &BTreeMap<LevelId, Level>,
) -> Option<(ContextId, Level)> {
    marked_at(kernel, kernel.signature.former_context_id(id)?, renaming)
}

/// The environment the declaration of the former `id` is read in at a
/// mention at `instance` (`lang.md` 1.4), and the instance the values it
/// types stand at. At an instance, each place stands at its node, under the
/// constraints of the former's scheme over every level of its statement,
/// and each place must be an own level of that scheme. With none, as the
/// checker writes a former: a new node for each level no field names, under
/// its scheme, and the others as they are.
///
/// # Cost
///
/// A lookup of the scheme, one constraint for each of its edges, and a
/// renaming of as many levels.
///
/// # Called by
///
/// `crate::typing::type_con_type`, `crate::typing::ctor_type`.
pub(crate) fn former_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    instance: &Instance,
    at: Origin,
) -> Result<(Env, Instance), Refusal> {
    let Some(nodes) = instance else {
        let env = mention(kernel, crate::level::Declared::Former(id), at).unwrap_or_default();
        return Ok((env, None));
    };
    // The instance satisfies the context the checker declared of the
    // former's block.
    let signature = kernel.signature;
    let (Some(context), Some(scheme)) = (
        signature.former_context_id(id),
        signature.former_context(id),
    ) else {
        return Err(kernel.refuse(at, Why::Instance));
    };
    if scheme.levels.len() != nodes.len() {
        return Err(kernel.refuse(at, Why::Instance));
    }
    let renaming: BTreeMap<LevelId, Level> = scheme
        .levels
        .iter()
        .copied()
        .zip(nodes.iter().copied())
        .collect();
    let global = kernel.global;
    kernel.levels.instance(context, &renaming, global, at);
    let inner = former_marked_at(kernel, id, &renaming);
    Ok((Env::renamed_at(renaming, inner), Some(Rc::clone(nodes))))
}

/// The environment the declaration of the former `id` is read in for a
/// value of it at `instance`: each place at its node, nothing more
/// (`lang.md` 1.4). The empty one where the value stands at no instance.
///
/// # Cost
///
/// A lookup of the places and a renaming of as many levels.
pub(crate) fn former_env<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    instance: &Instance,
) -> Env {
    let instance = &former_standing(kernel, id, instance);
    match (instance, former_places(kernel, id)) {
        (Some(nodes), Some(own)) => {
            let renaming: BTreeMap<LevelId, Level> =
                own.into_iter().zip(nodes.iter().copied()).collect();
            let inner = former_marked_at(kernel, id, &renaming);
            Env::renamed_at(renaming, inner)
        }
        _ => Env::new(),
    }
}

/// [`standing`] for a mention of the former `id` or of one of its
/// constructors: a value the kernel built at no instance stands at new
/// nodes outside the block of the former (`lang.md` 1.4).
///
/// # Cost
///
/// A clone of the instance; with none, as [`fresh_outside`].
pub(crate) fn former_standing<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    instance: &Instance,
) -> Instance {
    if instance.is_some() {
        return instance.clone();
    }
    let context = kernel.signature.former_context_id(id);
    let near = kernel.cache.near;
    let fresh = fresh_outside(kernel, context, near);
    if let Some(nodes) = &fresh
        && let Some(mark) = former_mark(kernel, id)
        && let Some(place) = former_places(kernel, id).and_then(|own| own.binary_search(&mark).ok())
        && let Some(&node) = nodes.get(place)
    {
        kernel.levels.note_mark_node(node);
    }
    fresh
}

/// The levels of the former `id` the places of an instance of it stand
/// for: the own levels of the scheme the checker read, in its order.
///
/// # Cost
///
/// A lookup and a copy of the own levels.
pub(crate) fn former_places<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: TypeConId,
) -> Option<Vec<LevelId>> {
    kernel
        .signature
        .former_context(id)
        .map(|scheme| scheme.levels.clone())
}

/// The levels of the definition `id` the places of an instance of it stand
/// for: the own levels of the scheme the checker read, in its order, which
/// [`mention_type`] checks are own levels of the kernel's scheme too.
///
/// # Cost
///
/// A lookup and a copy of the own levels.
pub(crate) fn places<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<Vec<LevelId>> {
    kernel
        .signature
        .level_context(id)
        .map(|scheme| scheme.levels.clone())
}

/// The nodes of the levels the places of an instance of the definition `id`
/// stand for, each at its own node: the instance an empty one stands for.
///
/// # Cost
///
/// A lookup of the scheme and of the node of each of its own levels.
///
/// # Called by
///
/// `crate::conv::one_definition`.
pub(crate) fn own_nodes<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Vec<Level> {
    let own = places(kernel, id).unwrap_or_default();
    own.into_iter()
        .map(|level| kernel.levels.of_core(level))
        .collect()
}

/// The environment the body and the type of `id` are read under at a
/// mention the kernel made with no instance (`lang.md` 1.4): new nodes
/// under the constraints of its block outside the block, its own levels
/// inside it.
///
/// # Cost
///
/// As [`standing`], and a renaming of its levels.
pub(crate) fn standing_env<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Env {
    let instance = standing(kernel, id, &None);
    instance_env(kernel, id, &instance)
}

/// The environment the body and the type of `id` are read under at
/// `instance`: each own level at the node of its place, and each inner
/// level at the mark of the instance (`lang.md` 1.4). The empty one for its
/// own levels.
fn instance_env<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId, instance: &Instance) -> Env {
    match (instance, places(kernel, id)) {
        (Some(nodes), Some(own)) => {
            let renaming: BTreeMap<LevelId, Level> =
                own.into_iter().zip(nodes.iter().copied()).collect();
            let inner = kernel
                .signature
                .context_id(id)
                .and_then(|context| marked_at(kernel, context, &renaming));
            Env::renamed_at(renaming, inner)
        }
        _ => Env::new(),
    }
}

/// The context `context` of a member mentioned and the node its mark
/// stands at under `renaming`, where it has inner levels (`lang.md` 1.4):
/// each member writes levels of its own, so its inner levels are its own.
fn marked_at<S: Terms>(
    kernel: &Kernel<'_, S>,
    context: ContextId,
    renaming: &BTreeMap<LevelId, Level>,
) -> Option<(ContextId, Level)> {
    let mark = kernel.levels.within(kernel.signature, context)?.mark?;
    Some((context, *renaming.get(&mark)?))
}

/// The node a sort at `level` stands at under `env` (`lang.md` 1.4): the
/// node the mention it reads gives an own level, the node of an inner level
/// read at the mark of the mention, and otherwise the node of the level.
///
/// # Cost
///
/// A lookup; for an inner level read the first time, the constraints the
/// check of its definition put on it.
pub(crate) fn level_in<S: Terms>(kernel: &mut Kernel<'_, S>, env: &Env, level: LevelId) -> Level {
    if let Some(node) = env.level(level) {
        return node;
    }
    if let Some(renaming) = env.levels()
        && let Some((context, mark)) = renaming.inner
        && let Some(within) = kernel.levels.within(kernel.signature, context)
        && within.inner.contains(&level)
    {
        let at = (kernel.global, kernel.cache.near);
        return kernel
            .levels
            .inner_node(context, level, mark, &renaming.own, at);
    }
    let here = kernel
        .signature
        .context_id(kernel.global)
        .map(|context| kernel.signature.block_of(context));
    let global = kernel.global;
    kernel.levels.read_level(level, global, here)
}

/// The declared type of `id` at `instance`, the nodes a value of it stands
/// at (`lang.md` 1.4): its declared type where it stands at its own levels.
///
/// # Cost
///
/// [`declared_type`], or with an instance one evaluation of the type.
pub fn type_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    instance: &Instance,
    at: Origin,
) -> Result<Value, Refusal> {
    if instance.is_none() {
        return declared_type(kernel, id, at);
    }
    let env = instance_env(kernel, id, instance);
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    eval(kernel, &env, decl.ty)
}

/// The type of a mention of `id` whose instance writes the sorts `written`:
/// its declared type, at the instance where it writes one, under the
/// constraints of its scheme (`lang.md` 1.4). The places of the instance
/// stand for the levels the checker's scheme lists ([`places`]); each must
/// be an own level of the scheme the kernel read, and the own levels the
/// instance leaves out stand at themselves. A mention that writes none is
/// read by [`declared_type`].
///
/// # Cost
///
/// With an instance, a read of each sort, one constraint for each edge of
/// the scheme, and one evaluation of the type.
///
/// # Called by
///
/// `crate::typing::type_of_term`, `crate::typing::global_type`.
pub fn mention_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    written: lus_term::term::Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    if written.is_empty() {
        return declared_type(kernel, id, at);
    }
    // The instance satisfies the context the checker declared of the
    // global's block.
    let signature = kernel.signature;
    let (Some(context), Some(scheme)) = (signature.context_id(id), signature.level_context(id))
    else {
        return Err(kernel.refuse(at, Why::Instance));
    };
    if scheme.levels.len() != written.len() as usize {
        return Err(kernel.refuse(at, Why::Instance));
    }
    let Some(Some(nodes)) = instance_at(kernel, &Env::new(), id, written, at).ok() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let renaming: BTreeMap<LevelId, Level> = scheme
        .levels
        .iter()
        .copied()
        .zip(nodes.iter().copied())
        .collect();
    let global = kernel.global;
    kernel.levels.instance(context, &renaming, global, at);
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let inner = marked_at(kernel, context, &renaming);
    eval(kernel, &Env::renamed_at(renaming, inner), decl.ty)
}

/// The name of the global `id` with nothing applied: one value for every
/// mention in the run.
fn global_value<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Value {
    let at = id.index() as usize;
    if kernel.global_values.len() <= at {
        kernel.global_values.resize(at.saturating_add(1), None);
    }
    match &mut kernel.global_values[at] {
        Some(known) => known.clone(),
        slot @ None => slot
            .insert(Value::new(ValueKind::Global(id, Few::new(), None)))
            .clone(),
    }
}

/// How many binders a telescope has, its second part included, as
/// [`binders`] gives them, without making the list.
///
/// # Cost
///
/// Constant time: reads the length of one or two telescopes of the store.
///
/// # Called by
///
/// [`apply`], `crate::conv::eta`, [`crate::size::check_table`],
/// `crate::typing::array_asked`.
pub fn binder_count<S: Terms>(
    kernel: &Kernel<'_, S>,
    telescope: &Telescope,
    at: Origin,
) -> Result<usize, Refusal> {
    if let Some(made) = &telescope.made {
        return Ok(made.binders.len());
    }
    let store = kernel.store;
    let Some(first) = store.telescope(telescope.id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut count = first.len();
    if let Some(rest) = telescope.rest {
        let Some(rest) = store.telescope(rest) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        count = count.saturating_add(rest.len());
    }
    Ok(count)
}

/// The type of `binder`, one of the binders of `telescope`, with the values
/// of the binders before it.
///
/// # Cost
///
/// For a telescope typing made, a map of `earlier` and one [`substitute`] into
/// the stored type. For one still in the store, `earlier` is pushed on the
/// environment, once, and the type is evaluated by [`eval`]. Either way it is
/// linear in `earlier`, so a caller that reads the types of all the binders of a
/// telescope in turn, as `crate::forms::record_of` and
/// `crate::conv::telescopes` do, pays the square of the number of binders.
///
/// # Called by
///
/// `crate::forms::record_of`, `crate::forms::is_cell_type`,
/// `crate::conv::telescopes`, `crate::cells::given_values`.
pub fn binder_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: &Telescope,
    binder: &Binder,
    earlier: &[Value],
) -> Result<Value, Refusal> {
    // The binders that typing computed hold their types: the one after
    // `earlier`, with those values for the binders before it.
    if let Some(made) = &telescope.made {
        let Some(ty) = made.types.get(earlier.len()) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let map: BTreeMap<Lvl, Value> = (0u32..)
            .zip(earlier)
            .map(|(number, value)| (Lvl(made.first.0.saturating_add(number)), value.clone()))
            .collect();
        return substitute(kernel, ty, &map);
    }
    eval(kernel, &telescope.env.extend(earlier), binder.ty)
}

/// One past the highest de Bruijn index `term` names past its own binders:
/// zero where it names no local of the scope it stands in.
///
/// # Cost
///
/// One [`facts`] of the term: a walk of it the first time in the run, and a
/// lookup after.
///
/// # Called by
///
/// `lus_backend::lower::body::lambda::Lowering::names_outside`.
pub fn loose<S: Terms>(kernel: &mut Kernel<'_, S>, term: TermId) -> Result<u32, Refusal> {
    Ok(facts(kernel, term)?.loose)
}

/// What `term` names past its own binders, and whether it makes a
/// closure, read off the term once for the run.
fn facts<S: Terms>(kernel: &mut Kernel<'_, S>, term: TermId) -> Result<TermFacts, Refusal> {
    if let Some(known) = kernel.terms.get(&term)
        && lus_term::read_set::replay(&term_read(kernel, term, FACTS_READ))
    {
        return Ok(known.clone());
    }
    let (known, reads) = lus_term::read_set::capture(|| facts_of(kernel, term));
    let known = known?;
    if lus_term::read_set::on() {
        kernel.term_reads.entry(term).or_default()[FACTS_READ] = reads;
    }
    // The value found stays: what the term names does not change.
    kernel.terms.entry(term).or_insert_with(|| known.clone());
    Ok(known)
}

/// What [`facts`] finds of a term not kept.
fn facts_of<S: Terms>(kernel: &mut Kernel<'_, S>, term: TermId) -> Result<TermFacts, Refusal> {
    let at = place(kernel, term);
    let Some(node) = kernel.store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut known = TermFacts {
        loose: 0,
        closes: matches!(
            node,
            Term::Pi(..) | Term::Lam(..) | Term::TupleTy(..) | Term::Fix(_) | Term::Match(_)
        ),
        value: None,
    };
    match node {
        Term::Var(ix) => known.loose = ix.0.saturating_add(1),
        _ => {
            let Ok(children) = lus_term::children::children(kernel.store, kernel.signature, node)
            else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            for child in children {
                enter(kernel, at)?;
                let inner = facts(kernel, child.term);
                leave(kernel);
                let inner = inner?;
                known.loose = known.loose.max(inner.loose.saturating_sub(child.binders));
                known.closes |= inner.closes;
            }
        }
    }
    Ok(known)
}

/// What a closure stands for with `arguments` for its binders.
///
/// # Cost
///
/// A closure of a term extends its environment by `arguments`, linear in their
/// number, and evaluates the body once by [`eval`]. A closure of a value
/// checks the arity, builds a map of `arguments` and runs one [`substitute`] over the
/// stored value.
///
/// # Called by
///
/// [`apply`], `crate::conv::structural`, `crate::cells::given_values`,
/// `crate::typing::app_type`, `crate::typing::array_asked`.
pub fn open<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    closure: &Closure,
    args: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    match closure {
        Closure::Term { env, term } => eval(kernel, &env.extend(args), *term),
        Closure::Value {
            first,
            count,
            value,
        } => {
            if args.len() != *count as usize {
                return Err(kernel.refuse(at, Why::Arity));
            }
            let map: BTreeMap<Lvl, Value> = args
                .iter()
                .enumerate()
                .map(|(at, arg)| {
                    let offset = u32::try_from(at).unwrap_or(u32::MAX);
                    (Lvl(first.0.saturating_add(offset)), arg.clone())
                })
                .collect();
            substitute(kernel, value, &map)
        }
    }
}

/// `count` variables at the levels `depth`, `depth + 1`, and so on: what a
/// comparison or a check puts for binders it goes under.
///
/// # Cost
///
/// Makes `count` values, linear in `count`.
///
/// # Called by
///
/// `crate::conv::matches`, `crate::matching::take_apart`,
/// `crate::typing::ask_sorts`, `crate::typing::array_asked`.
pub fn fresh(depth: Lvl, count: usize) -> Vec<Value> {
    (0..count)
        .map(|at| {
            let offset = u32::try_from(at).unwrap_or(u32::MAX);
            Value::var(Lvl(depth.0.saturating_add(offset)))
        })
        .collect()
}

// ---- substitution -------------------------------------------------------------

/// What a substitution has done so far, by the address of what it was given,
/// so a value shared in many places is rewritten once. Each entry keeps what
/// it was given, so its address names nothing else while the entry lives.
struct Substitution<'m> {
    map: &'m BTreeMap<Lvl, Value>,
    values: FxMap<usize, (Value, Value)>,
    envs: FxMap<usize, (Env, Env)>,
}

/// `value` with every variable of `map` replaced by what the map gives it,
/// the eliminations waiting on it run on the replacement. The replacements are
/// taken as they are: no variable inside them is replaced.
///
/// A part that mentions no variable of the map is given back as it is, the
/// same value and not a copy, so what two values share they still share
/// after it. Each value knows which variables it may mention, so a part
/// that mentions none of the map is not read at all.
///
/// It is how a `Closure::Value` is opened, how the type of a `Lam` is made one,
/// and how a context whose variables got definitions is read again.
///
/// # Cost
///
/// Walks every part of `value` that may mention a variable of `map`, once for
/// each distinct node (the work is memoised by address, so a part shared in many
/// places is rewritten once), with a map lookup at each variable. A part that
/// mentions none costs nothing. Each replacement reached is run on the
/// eliminations waiting on it ([`replay`]), which can reduce. The memo is
/// built for this call alone: a caller that substitutes many values one after
/// another walks what they share again each time, and [`Substituting`] is for it.
///
/// # Called by
///
/// [`open`], [`binder_type`], `crate::matching::unify_typed`,
/// `crate::matching::take_apart`, `crate::matching::ctor_branch`.
pub fn substitute<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    map: &BTreeMap<Lvl, Value>,
) -> Result<Value, Refusal> {
    Substituting::new(map).value(kernel, value)
}

/// One substitution over several values: what the values share is rewritten
/// once, and they share it after as they did before.
///
/// # Invariants
///
/// Every entry of the memo keeps the value it was keyed by, so the address it
/// names is not reused while the entry lives. The map is not changed after
/// `new`.
pub(crate) struct Substituting<'m>(Substitution<'m>);

impl<'m> Substituting<'m> {
    /// The substitution of `map`, with nothing rewritten yet.
    ///
    /// # Cost
    ///
    /// Constant time: two empty tables.
    pub(crate) fn new(map: &'m BTreeMap<Lvl, Value>) -> Self {
        Substituting(Substitution {
            map,
            values: FxMap::default(),
            envs: FxMap::default(),
        })
    }

    /// `value` under the substitution, as [`substitute`] gives it.
    ///
    /// # Cost
    ///
    /// As [`substitute`], less what an earlier call of this substitution already
    /// rewrote: a node reached twice, by this value or an earlier one, is
    /// rewritten once.
    ///
    /// # Called by
    ///
    /// [`substitute`], `crate::matching::refine`.
    pub(crate) fn value<S: Terms>(
        &mut self,
        kernel: &mut Kernel<'_, S>,
        value: &Value,
    ) -> Result<Value, Refusal> {
        if self.0.map.is_empty() {
            return Ok(value.clone());
        }
        // Running the eliminations on a replacement reduces, so a
        // substitution counts its steps as an evaluation does.
        begin(kernel);
        let done = subst_value(kernel, &mut self.0, value);
        end(kernel);
        done
    }
}

fn subst_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    value: &Value,
) -> Result<Value, Refusal> {
    // A value that mentions no variable of the map is what it was, and
    // nothing of it is read.
    if !value.reach().may_mention_any(work.map) {
        return Ok(value.clone());
    }
    if let Some((_, done)) = work.values.get(&value.address()) {
        return Ok(done.clone());
    }
    enter(kernel, Origin::CHECKER)?;
    let made = subst_kind(kernel, work, value);
    leave(kernel);
    let made = made?;
    work.values
        .insert(value.address(), (value.clone(), made.clone()));
    Ok(made)
}

/// True when each value of `made` is the value of `given` at its place, not
/// a copy of it.
fn same_values(made: &[Value], given: &[Value]) -> bool {
    made.len() == given.len() && made.iter().zip(given).all(|(one, other)| one.same(other))
}

/// True when each elimination of `made` is the one of `given` at its place,
/// over the same values and the same environment.
fn same_spine(made: &[Elim], given: &[Elim]) -> bool {
    made.len() == given.len()
        && made.iter().zip(given).all(|pair| match pair {
            (Elim::App(one), Elim::App(other)) => same_values(one, other),
            (Elim::Proj(one), Elim::Proj(other)) => one == other,
            (Elim::Match(one, env), Elim::Match(other, given)) => one == other && env.same(given),
            _ => false,
        })
}

/// True when the two telescopes are under the same environment and have
/// the same made binders.
fn same_telescope(made: &Telescope, given: &Telescope) -> bool {
    made.env.same(&given.env)
        && match (&made.made, &given.made) {
            (None, None) => true,
            (Some(one), Some(other)) => Rc::ptr_eq(one, other),
            _ => false,
        }
}

/// True when the two closures hold the same environment or the same value.
fn same_closure(made: &Closure, given: &Closure) -> bool {
    match (made, given) {
        (Closure::Term { env, .. }, Closure::Term { env: given, .. }) => env.same(given),
        (Closure::Value { value, .. }, Closure::Value { value: given, .. }) => value.same(given),
        _ => false,
    }
}

fn subst_kind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    value: &Value,
) -> Result<Value, Refusal> {
    let kind = match value.kind() {
        ValueKind::Var(lvl, spine) => {
            let made = subst_spine(kernel, work, spine)?;
            if let Some(replacement) = work.map.get(lvl) {
                let replacement = replacement.clone();
                return replay(kernel, replacement, &made, Origin::CHECKER);
            }
            if same_spine(&made, spine) {
                return Ok(value.clone());
            }
            ValueKind::Var(*lvl, made)
        }
        ValueKind::Global(id, spine, instance) => {
            let made = subst_spine(kernel, work, spine)?;
            if same_spine(&made, spine) {
                return Ok(value.clone());
            }
            ValueKind::Global(*id, made, instance.clone())
        }
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => {
            return Ok(value.clone());
        }
        ValueKind::Frame(at) => {
            let made = subst_value(kernel, work, at)?;
            if made.same(at) {
                return Ok(value.clone());
            }
            ValueKind::Frame(made)
        }
        ValueKind::ValueAt(ty, at) => {
            let made_ty = subst_value(kernel, work, ty)?;
            let made = subst_value(kernel, work, at)?;
            if made_ty.same(ty) && made.same(at) {
                return Ok(value.clone());
            }
            ValueKind::ValueAt(made_ty, made)
        }
        ValueKind::FrozenValue(ty, at) => {
            let made_ty = subst_value(kernel, work, ty)?;
            let made = subst_value(kernel, work, at)?;
            if made_ty.same(ty) && made.same(at) {
                return Ok(value.clone());
            }
            ValueKind::FrozenValue(made_ty, made)
        }
        ValueKind::FieldAt(at, field) => {
            let made = subst_value(kernel, work, at)?;
            if made.same(at) {
                return Ok(value.clone());
            }
            ValueKind::FieldAt(made, *field)
        }
        ValueKind::ArmAt(at, ctor, field) => {
            let made = subst_value(kernel, work, at)?;
            if made.same(at) {
                return Ok(value.clone());
            }
            ValueKind::ArmAt(made, *ctor, *field)
        }
        ValueKind::Pi(telescope, closure, class) => {
            let made = subst_telescope(kernel, work, telescope)?;
            let under = subst_closure(kernel, work, closure)?;
            if same_telescope(&made, telescope) && same_closure(&under, closure) {
                return Ok(value.clone());
            }
            ValueKind::Pi(made, under, *class)
        }
        ValueKind::Lam(telescope, closure) => {
            let made = subst_telescope(kernel, work, telescope)?;
            let under = subst_closure(kernel, work, closure)?;
            if same_telescope(&made, telescope) && same_closure(&under, closure) {
                return Ok(value.clone());
            }
            ValueKind::Lam(made, under)
        }
        ValueKind::TupleTy(telescope, class) => {
            let made = subst_telescope(kernel, work, telescope)?;
            if same_telescope(&made, telescope) {
                return Ok(value.clone());
            }
            ValueKind::TupleTy(made, *class)
        }
        ValueKind::Tuple(fields) => {
            let made = subst_values(kernel, work, fields)?;
            if same_values(&made, fields) {
                return Ok(value.clone());
            }
            ValueKind::Tuple(made)
        }
        ValueKind::TypeCon(id, args, instance) => {
            let made = subst_values(kernel, work, args)?;
            if same_values(&made, args) {
                return Ok(value.clone());
            }
            ValueKind::TypeCon(*id, made, instance.clone())
        }
        ValueKind::Ctor(id, args, instance) => {
            let made = subst_values(kernel, work, args)?;
            if same_values(&made, args) {
                return Ok(value.clone());
            }
            return make_ctor(kernel, *id, made, instance.clone(), Origin::CHECKER);
        }
        ValueKind::Fix(id, env, spine) => {
            let under = subst_env(kernel, work, env)?;
            let made = subst_spine(kernel, work, spine)?;
            if under.same(env) && same_spine(&made, spine) {
                return Ok(value.clone());
            }
            ValueKind::Fix(*id, under, made)
        }
        ValueKind::Decided(id, spine, at) => {
            let made = subst_spine(kernel, work, spine)?;
            if same_spine(&made, spine) {
                return Ok(value.clone());
            }
            ValueKind::Decided(*id, made, at.clone())
        }
        ValueKind::Proof(proof) => {
            let under = subst_env(kernel, work, &proof.env)?;
            let made = subst_spine(kernel, work, &proof.spine)?;
            if under.same(&proof.env) && same_spine(&made, &proof.spine) {
                return Ok(value.clone());
            }
            ValueKind::proof(proof.term, under, made)
        }
        ValueKind::Cast(held) => {
            let (from, to, cast, spine) = (&held.from, &held.to, &held.value, &held.spine);
            let made_from = subst_value(kernel, work, from)?;
            let made_to = subst_value(kernel, work, to)?;
            let made = subst_value(kernel, work, cast)?;
            let elims = subst_spine(kernel, work, spine)?;
            if made_from.same(from)
                && made_to.same(to)
                && made.same(cast)
                && same_spine(&elims, spine)
            {
                return Ok(value.clone());
            }
            ValueKind::cast(made_from, made_to, made, elims)
        }
        ValueKind::Array(elem, len) => {
            let made = subst_value(kernel, work, elem)?;
            let count = subst_value(kernel, work, len)?;
            if made.same(elem) && count.same(len) {
                return Ok(value.clone());
            }
            ValueKind::Array(made, count)
        }
    };
    Ok(Value::new(kind))
}

fn subst_values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    values: &[Value],
) -> Result<Few<Value>, Refusal> {
    let mut out = Few::with_capacity(values.len());
    for value in values {
        out.push(subst_value(kernel, work, value)?);
    }
    Ok(out)
}

fn subst_spine<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    spine: &[Elim],
) -> Result<Spine, Refusal> {
    let mut out = Few::with_capacity(spine.len());
    for elim in spine {
        out.push(match elim {
            Elim::App(args) => Elim::App(subst_values(kernel, work, args)?),
            Elim::Proj(field) => Elim::Proj(*field),
            Elim::Match(id, env) => Elim::Match(*id, subst_env(kernel, work, env)?),
        });
    }
    Ok(out)
}

fn subst_telescope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    telescope: &Telescope,
) -> Result<Telescope, Refusal> {
    let made = match &telescope.made {
        Some(made) => {
            let types = subst_values(kernel, work, &made.types)?;
            if same_values(&types, &made.types) {
                Some(made.clone())
            } else {
                Some(Rc::new(Made {
                    binders: made.binders.clone(),
                    first: made.first,
                    types: types.into_vec(),
                    some: made.some,
                }))
            }
        }
        None => None,
    };
    Ok(Telescope {
        env: subst_env(kernel, work, &telescope.env)?,
        id: telescope.id,
        rest: telescope.rest,
        implicit_first: telescope.implicit_first,
        made,
    })
}

fn subst_closure<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    closure: &Closure,
) -> Result<Closure, Refusal> {
    Ok(match closure {
        Closure::Term { env, term } => Closure::Term {
            env: subst_env(kernel, work, env)?,
            term: *term,
        },
        // The variables of the closure's own binders are its alone, so the
        // map never names them and nothing is captured.
        Closure::Value {
            first,
            count,
            value,
        } => Closure::Value {
            first: *first,
            count: *count,
            value: subst_value(kernel, work, value)?,
        },
    })
}

/// The environment with every value substituted. It is rebuilt from the
/// bottom in a loop, sharing the part below a cell already rebuilt, so a long
/// environment costs no stack. A cell whose values and whose cells below
/// are what they were is kept as it is.
fn subst_env<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    work: &mut Substitution<'_>,
    env: &Env,
) -> Result<Env, Refusal> {
    let mut cells: Vec<&Env> = Vec::new();
    let mut at = env;
    let mut rebuilt = loop {
        // The cells from here down mention no variable of the map, and
        // are kept as they are.
        if !at.reach().may_mention_any(work.map) {
            break at.clone();
        }
        if let Some((_, done)) = work.envs.get(&at.address()) {
            break done.clone();
        }
        match at.split() {
            None => break Env::new(),
            Some((_, rest)) => {
                cells.push(at);
                at = rest;
            }
        }
    };
    for cell in cells.into_iter().rev() {
        if let Some((values, rest)) = cell.split() {
            let made = values
                .iter()
                .map(|value| subst_value(kernel, work, value))
                .collect::<Result<Few<Value>, Refusal>>()?;
            let kept = made
                .iter()
                .zip(values)
                .all(|(made, value)| made.same(value));
            rebuilt = if kept && rebuilt.same(rest) {
                cell.clone()
            } else {
                rebuilt.extend(&made)
            };
            work.envs
                .insert(cell.address(), (cell.clone(), rebuilt.clone()));
        }
    }
    Ok(rebuilt)
}

// ---- weak head normal form ----------------------------------------------------

/// The weak head normal form of `value`: its head unfolded and its waiting
/// eliminations run as far as the rules of evaluation go. More than
/// `MAX_STEPS` steps refuse with `Why::Limit`.
///
/// # Cost
///
/// A value asked before is one lookup: the form found is kept with the value.
/// Otherwise one [`whnf_to`], which takes one [`unfold_once`] for each head it
/// unfolds, and each of those tries the rules for a machine extern, a literal
/// builtin, a layout, a kept list and a definition in turn. Only the head is
/// stepped; the arguments are not walked. The body of a global is evaluated and
/// reduced once per check of a global ([`whnf_term`]), not once per unfolding.
///
/// # Invariants
///
/// Never writes to the store. The head it returns is not one [`reducible`]
/// would say can change.
///
/// # Mirrors
///
/// `lus_core::value::Lazy::get`, the unfolding of a transparent global to its
/// body, `lang.md` 2.2.
///
/// # Called by
///
/// `crate::conv::unfold_lazily`, `crate::cells::named_at`,
/// `crate::forms::sized_type`, `crate::held::is_inside`,
/// [`crate::depth::goal_on_depth`].
pub fn whnf<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<Value, Refusal> {
    // A value and what `whnf` reads never change, so the form found is kept
    // with the value: a value asked again costs nothing.
    if let Some(known) = value.known_normal() {
        return Ok(known);
    }
    let (found, reads) = lus_term::read_set::capture(|| whnf_to(kernel, value, &[]));
    let found = found?;
    value.keep_normal(&found, reads);
    Ok(found)
}

/// The head of `value` unfolded as `whnf` unfolds it, but no further than
/// a call of one of `heads`: such a call is given back as it stands. It is
/// how a proposition that is a function with a body, as `FixedIntegerLessOrEqual` is, is read
/// by its name (`lang.md` 3.1).
///
/// # Cost
///
/// As [`whnf`], without the memo on the value, and one scan of `heads` (at most a
/// few names) for each head it steps through.
///
/// # Called by
///
/// [`whnf`], [`kept_list`], `crate::cells::named_cells`,
/// [`crate::size::rep_value`].
pub(crate) fn whnf_to<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    heads: &[Option<GlobalId>],
) -> Result<Value, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    begin(kernel);
    let found = unfold_head(kernel, value.clone(), heads);
    end(kernel);
    leave(kernel);
    found
}

/// True when `whnf` could change the head of `value`: a call of a transparent
/// global with a body, a call of a builtin that a literal rule computes or of
/// a machine extern that has an equation, a call of `length`, `content_at`
/// or `contents`, which compute on a list kept as calls, a call of `nodes`,
/// which computes on a constructor, a call of `lane`,
/// which computes on what `splat` and `insert` give, or a
/// transparent `Fix` that is called or is a loop with no binder. Conversion
/// never calls two such values different without unfolding them.
///
/// # Cost
///
/// Constant time: a fixed number of lookups in the signature, among them
/// [`machine`], which scans the lists of the machine externs.
///
/// # Called by
///
/// `crate::conv::compare_values`, `crate::conv::unfold_height`,
/// [`closed_number`].
pub fn reducible<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> bool {
    match value.kind() {
        ValueKind::Global(id, spine, ..) => {
            unfoldable(kernel, *id)
                || (builtin(kernel, *id).is_some() && matches!(spine.first(), Some(Elim::App(_))))
                || (machine(kernel, *id).is_some() && matches!(spine.first(), Some(Elim::App(_))))
                || (layout_primitive(kernel, *id) && matches!(spine.first(), Some(Elim::App(_))))
                || (reads_kept(kernel, *id).is_some()
                    && matches!(spine.first(), Some(Elim::App(_))))
                || (is_lane(kernel, *id) && matches!(spine.first(), Some(Elim::App(_))))
                || (kernel.signature.builtins().global(Known::PreludeNodes) == Some(*id)
                    && matches!(spine.first(), Some(Elim::App(_))))
        }
        ValueKind::Fix(id, _, spine) => {
            kernel
                .store
                .fix_data(*id)
                .is_some_and(|data| data.unfold == Unfold::Transparent)
                && (is_stateless_loop(kernel, *id) || matches!(spine.first(), Some(Elim::App(_))))
        }
        _ => false,
    }
}

/// True when a call of this global unfolds to its body: a transparent
/// definition that has one and is no action, whose call is no term (rule 6
/// of `lang.md` 1.3).
///
/// # Cost
///
/// Constant time: lookups in the signature.
///
/// # Mirrors
///
/// `lus_core::eval::global_value`, when a global is glued to its body,
/// `lang.md` 1.3.
///
/// # Called by
///
/// [`reducible`], [`global_height`], `crate::conv::same_call`,
/// `crate::class::Walk::call_that_waits`.
pub fn unfoldable<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    !kernel.is_action(id)
        && !kernel.is_lemma(id)
        && kernel.signature.global(id).is_some_and(|decl| {
            decl.kind == GlobalKind::Def && decl.unfold == Unfold::Transparent && decl.has_body()
        })
}

/// The weak head normal form of `term` under `env`, from the cache when this
/// term was seen under this very environment in the check of this global.
///
/// # Cost
///
/// A hit is one lookup. A miss is one [`eval`] and one [`whnf`] of its value, and
/// an insert that keeps the environment alive until the check of the global
/// ends ([`Cache::clear`]).
///
/// # Called by
///
/// [`unfold_global`], `crate::typing::tuple_type`,
/// [`crate::typing::is_value_form`], `crate::marks::Walk::count_term`,
/// `crate::atomic::Walk::walk_term`.
pub fn whnf_term<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    term: TermId,
) -> Result<Value, Refusal> {
    let key = (term.index(), env.address());
    if let Some((kept, value)) = kernel.cache.whnf.get(&key)
        && kept.same(env)
    {
        return Ok(value.clone());
    }
    let value = eval(kernel, env, term)?;
    let value = whnf(kernel, &value)?;
    kernel.cache.whnf.insert(key, (env.clone(), value.clone()));
    Ok(value)
}

fn unfold_head<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: Value,
    heads: &[Option<GlobalId>],
) -> Result<Value, Refusal> {
    let mut value = value;
    // The value asked about keeps its step, and the values the walk passes
    // through do not: a walk that runs to the limit of steps would hold
    // every one of them.
    let mut asked = true;
    loop {
        if let ValueKind::Global(id, spine, ..) = value.kind()
            && heads.contains(&Some(*id))
            && matches!(spine.as_slice(), [Elim::App(_)])
        {
            return Ok(value);
        }
        let next = if asked {
            unfold_once(kernel, &value)?
        } else {
            step_through(kernel, &value)?
        };
        asked = false;
        match next {
            Some(next) => value = next,
            None => return Ok(value),
        }
    }
}

/// The head of `value` unfolded once: a call of a transparent global or
/// `Fix` to its body, or a call a literal, machine, layout or lane rule
/// computes to what it computes. `None` when the head does not change:
/// `value` is in weak head normal form.
///
/// The step is kept with the value, as `whnf` keeps the form it found. A
/// reader that reads a call by what it computes to, as the reading of
/// `lang.md` 3.1 does, asks the same call for its step more than once:
/// first to test it for a closed number, then to read it. A step taken again
/// would give a new value, and every step under it would be taken again.
///
/// # Cost
///
/// Tries the rules of a machine extern, a literal builtin, a layout, a lane,
/// a kept list and a definition in turn, and one fires: [`equation`],
/// [`compute`], a layout, [`kept_list`], or an [`unfold_global`] or
/// [`unfold_fix`], which evaluates a body and then [`replay`]s the rest of the
/// spine. Each rule that does not fire costs a few lookups. A head whose spine
/// grows past `MAX_DEPTH` refuses with [`Why::Limit`].
///
/// # Called by
///
/// [`unfold_head`], `crate::positivity::Walker::unfolded`, `crate::conv::unfold_lazily`,
/// `crate::cells::held_by_name_at`.
pub fn unfold_once<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    if let Some(known) = value.known_step() {
        return Ok(known);
    }
    let (step, reads) = lus_term::read_set::capture(|| step_at_head(kernel, value));
    let step = step?;
    value.keep_step(step.as_ref(), reads);
    Ok(step)
}

/// What [`unfold_once`] gives, for a value a walk passes through: the step
/// the value kept, or one taken now and not kept.
///
/// # Cost
///
/// One lookup of the step the value kept; otherwise that of the step taken,
/// which [`unfold_once`] says.
pub(crate) fn step_through<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    match value.known_step() {
        Some(known) => Ok(known),
        None => step_at_head(kernel, value),
    }
}

/// What [`unfold_once`] gives, computed.
fn step_at_head<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let next = match value.kind() {
        ValueKind::Global(id, spine, instance) => {
            if let Some(computed) = machine_rule(kernel, *id, spine)? {
                computed
            } else if let Some(computed) = literal_rule(kernel, *id, spine)? {
                computed
            } else if let Some(computed) = layout_rule(kernel, *id, spine)? {
                computed
            } else if let Some(computed) = nodes_rule(kernel, *id, spine, instance)? {
                computed
            } else if let Some(computed) = repeat_rule(kernel, *id, spine, instance)? {
                computed
            } else if let Some(computed) = lane_rule(kernel, *id, spine)? {
                computed
            } else {
                match unfold_global(kernel, *id, spine, instance)? {
                    Some(unfolded) => unfolded,
                    None => return Ok(None),
                }
            }
        }
        ValueKind::Fix(id, env, spine) => match unfold_fix(kernel, *id, env, spine)? {
            Some(unfolded) => unfolded,
            None => return Ok(None),
        },
        // Cast-Reflexivity (`lang.md` 1.5): a `cast` between two types that convert
        // is its value, whatever its proof. It is asked of the two types as
        // they are, once neither computes further. Otherwise the cast computes
        // as [`cast_computed`] says.
        ValueKind::Cast(held) => {
            let (from, to, cast, spine) = (&held.from, &held.to, &held.value, &held.spine);
            let depth = from.reach().join_end(to.reach());
            let from = whnf(kernel, from)?;
            let to = whnf(kernel, to)?;
            if crate::conv::conv_fixed(kernel, depth, &from, &to)? {
                replay(kernel, cast.clone(), spine, Origin::CHECKER)?
            } else {
                match cast_computed(kernel, (&from, &to), cast, spine)? {
                    Some(computed) => computed,
                    None => return Ok(None),
                }
            }
        }
        _ => return Ok(None),
    };
    // A body that gives its own call back under one more elimination
    // unfolds without end, and each turn copies a longer spine: the spine is
    // held to the depth of a term.
    if spine_len(&next) > MAX_DEPTH as usize {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    Ok(Some(next))
}

/// The definitional height of the head of `value`, as Coq and Lean read
/// it: a call of a global or of a `Fix` that unfolds is one higher than the
/// highest global its body names, and any other head is 0. Conversion
/// unfolds the higher of two heads first, since it unfolds toward the
/// lower.
///
/// # Cost
///
/// A global is read once per run: the first call walks every term its body
/// reaches, and the heights of the globals it names, each once; later calls are
/// one lookup. A `Fix` is not kept: every call walks the whole body of the
/// `Fix` again, so `crate::conv::unfold_lazily` pays the size of the body each
/// time it compares two calls of local functions.
///
/// # Mirrors
///
/// [`lus_term::signature::Signature::height`], the height of a global,
/// `lang.md` 2.2.
///
/// # Called by
///
/// `crate::conv::unfold_lazily`, `crate::conv::unfold_height`.
pub(crate) fn height<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<u32, Refusal> {
    match value.kind() {
        ValueKind::Global(id, ..) => global_height(kernel, *id),
        ValueKind::Fix(id, ..) => {
            let Some(data) = kernel.store.fix_data(*id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            Ok(term_height(kernel, data.body)?.saturating_add(1))
        }
        _ => Ok(0),
    }
}

/// The definitional height of the global `id`.
fn global_height<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<u32, Refusal> {
    if let Some((known, reads)) = kernel.cache.heights.get(&id)
        && lus_term::read_set::replay(reads)
    {
        return Ok(*known);
    }
    let (height, reads) = lus_term::read_set::capture(|| global_height_of(kernel, id));
    let height = height?;
    kernel.cache.heights.insert(id, (height, reads));
    Ok(height)
}

/// [`global_height`] of a global not kept.
fn global_height_of<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<u32, Refusal> {
    let body = match kernel.signature.global(id) {
        Some(decl) if unfoldable(kernel, id) => decl.body(),
        _ => None,
    };
    let Some(body) = body else {
        return Ok(0);
    };
    // A body that names its own global, through a forward declaration,
    // reads it as 0 while it is read.
    kernel
        .cache
        .heights
        .insert(id, (0, lus_term::read_set::nothing()));
    Ok(term_height(kernel, body)?.saturating_add(1))
}

/// The highest definitional height of the globals the term `term` names.
fn term_height<S: Terms>(kernel: &mut Kernel<'_, S>, term: TermId) -> Result<u32, Refusal> {
    let store = kernel.store;
    let mut highest = 0;
    let mut waiting = vec![term];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(at) = waiting.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if let Term::Global(id, ..) = node {
            enter(kernel, Origin::CHECKER)?;
            let found = global_height(kernel, id);
            leave(kernel);
            highest = highest.max(found?);
            continue;
        }
        let Ok(children) = lus_term::children::children(store, kernel.signature, node) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        waiting.extend(children.iter().map(|child| child.term));
    }
    Ok(highest)
}

/// A call of a transparent global with a body, unfolded once; `None` when the
/// global has no body to unfold (an `external`, an `axiom`, or what may not
/// end) or is an action, which never unfolds.
fn unfold_global<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
    instance: &Instance,
) -> Result<Option<Value>, Refusal> {
    if kernel.is_action(id) {
        return Ok(None);
    }
    let Some(decl) = kernel.signature.global(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (GlobalKind::Def, Unfold::Transparent, Some(body)) = (decl.kind, decl.unfold, decl.body())
    else {
        return Ok(None);
    };
    let at = place(kernel, body);
    step(kernel, at)?;
    // A mention at an instance reads the body at its levels (`lang.md` 1.4).
    let instance = &standing(kernel, id, instance);
    let env = instance_env(kernel, id, instance);
    let body = match constant_type(kernel, id, instance)? {
        // A constant is a value in hand that is closed: a type names it by
        // its name, which unfolds where a step needs what the constant
        // holds, to its value form named at its type (`lang.md` 2.10).
        Some(ty) => {
            let value = eval(kernel, &env, body)?;
            let named = crate::cells::named(kernel, &crate::typing::Context::new(), &value, &ty)?;
            whnf(kernel, &named)?
        }
        None => whnf_term(kernel, &env, body)?,
    };
    replay(kernel, body, spine, at).map(Some)
}

/// The declared type of the global `id` when it is a constant: a
/// definition whose type is no function type and no sort, so its value is
/// a value the program may hold (`lang.md` 2.15). `None` for any other.
fn constant_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    instance: &Instance,
) -> Result<Option<Value>, Refusal> {
    let ty = type_at(kernel, id, instance, Origin::CHECKER)?;
    let normal = whnf(kernel, &ty)?;
    Ok(match normal.kind() {
        ValueKind::Pi(..) | ValueKind::Sort(..) => None,
        _ => Some(ty),
    })
}

/// True when `value` names a constant: its name, or a field of it read by
/// projections. A type names such a value by its name (`lang.md` 2.10).
///
/// # Cost
///
/// Constant, plus the [`declared_type`] of the global (kept after the first
/// mention) and one [`whnf`] of it (kept with the value).
///
/// # Called by
///
/// `crate::cells::named_at`, `crate::cells::held_by_name_at`.
pub(crate) fn names_constant<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<bool, Refusal> {
    let ValueKind::Global(id, spine, ..) = value.kind() else {
        return Ok(false);
    };
    if !spine.iter().all(|elim| matches!(elim, Elim::Proj(_))) {
        return Ok(false);
    }
    let defined = kernel
        .signature
        .global(*id)
        .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.has_body());
    Ok(defined && constant_type(kernel, *id, &None)?.is_some())
}

/// A call of a transparent `Fix`, unfolded once with the `Fix` itself in the
/// environment; `None` when it is opaque or not called. A loop with no binder
/// is its result, so it unfolds with no call.
fn unfold_fix<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: FixId,
    env: &Env,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if data.unfold == Unfold::Opaque {
        return Ok(None);
    }
    let at = place(kernel, data.body);
    let itself = Value::new(ValueKind::Fix(id, env.clone(), Few::new()));
    if is_stateless_loop(kernel, id) {
        step(kernel, at)?;
        let body = eval(kernel, &env.push(itself), data.body)?;
        return replay(kernel, body, spine, at).map(Some);
    }
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    if args.len() != kernel.store.telescope_len(data.telescope) as usize {
        return Err(kernel.refuse(at, Why::Arity));
    }
    step(kernel, at)?;
    if kernel.store.telescope(data.telescope).is_none() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let inner = env.extend(args);
    let body = eval(kernel, &inner.push(itself), data.body)?;
    replay(kernel, body, rest, at).map(Some)
}

// ---- closed numbers -----------------------------------------------------------

/// The builtins a literal rule computes (`lang.md` 2.11): the functions of
/// `Natural` that count, the one function of `Integer` that does, and the value of
/// a fixed integer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Builtin {
    Add,
    Sub,
    Half,
    Pow2,
    Mul,
    Div,
    Rem,
    Bitwise,
    IntDiff,
    Nat,
    Int,
    LowByte,
    /// `value(number(n))` of `bytes.lus` is `n`.
    ByteValue,
    BitsOf,
    /// `NaturalLessOrEqual` and `NaturalLess` of two closed numbers: `Unit`
    /// where the order holds and `Empty` where it does not.
    AtMost,
    Below,
}

/// The widest number `power_of_two` builds, in bits. A closed width past it is a
/// limit of the compiler: the number would not fit the memory of the
/// kernel.
pub const MAX_POW2: u32 = 1 << 16;

/// `layout(T)` of the prelude, as the value of `Layout` that section 5 gives
/// `T`, and `rep(T, value)`, the value seen through that layout (`lang.md`
/// 2.10), with the rest of the spine run on the result. `None` when the
/// global is neither, or the call is stuck: both are declared with no body.
fn layout_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    if !layout_primitive(kernel, id) {
        return Ok(None);
    }
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let computed = match args.as_slice() {
        [of] if kernel.signature.builtins().global(Known::PreludeLayoutOf) == Some(id) => {
            crate::size::layout_value(kernel, of)?
        }
        [of, value] => crate::size::rep_value(kernel, of, value)?,
        _ => None,
    };
    match computed {
        Some(computed) => replay(kernel, computed, rest, Origin::CHECKER).map(Some),
        None => Ok(None),
    }
}

/// A call of `nodes` of the prelude on a constructor or a closed number:
/// the number of constructors the value is made of (`lang.md` 2.14), with
/// the rest of the spine run on it. `None` for any other call.
///
/// # Cost
///
/// That of [`nodes_value`].
///
/// # Mirrors
///
/// `lus_core::eval::nodes_of`, whose answer this checks again.
fn nodes_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
    instance: &Instance,
) -> Result<Option<Value>, Refusal> {
    if kernel.signature.builtins().global(Known::PreludeNodes) != Some(id) {
        return Ok(None);
    }
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let [ty, value] = args.as_slice() else {
        return Ok(None);
    };
    match nodes_value(kernel, (id, instance), ty, value, 0)? {
        Some(computed) => replay(kernel, computed, rest, Origin::CHECKER).map(Some),
        None => Ok(None),
    }
}

/// `nodes(ty, value)`: one for a constructor and the nodes of each of its
/// fields at its type, and `n + 1` for a closed number `n`. What is closed
/// is added in binary, and the rest stays as calls under `natural_sum`.
/// `None` for a value that is neither.
///
/// # Cost
///
/// One weak head normal form of the value, and for a constructor of its
/// type, the types of its fields and the nodes of each: linear in the
/// constructors the value is made of.
fn nodes_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (id, instance): (GlobalId, &Instance),
    ty: &Value,
    value: &Value,
    rec: u32,
) -> Result<Option<Value>, Refusal> {
    if rec >= lus_term::error::MAX_DEPTH {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let forced = whnf(kernel, value)?;
    match forced.kind() {
        ValueKind::Nat(number) => {
            return Ok(Some(Value::new(ValueKind::Nat(number + 1u32))));
        }
        ValueKind::Ctor(..) => {}
        _ => return Ok(None),
    }
    let ty = whnf(kernel, ty)?;
    let Some((_, types, fields)) = crate::size::fields_of(kernel, &ty, &forced, true)? else {
        return Ok(None);
    };
    let mut closed = BigUint::from(1u32);
    let mut open: Vec<Value> = Vec::new();
    for (field_ty, field) in types.iter().zip(&fields) {
        match nodes_value(
            kernel,
            (id, instance),
            field_ty,
            field,
            rec.saturating_add(1),
        )? {
            Some(found) => match found.kind() {
                ValueKind::Nat(number) => closed += number,
                _ => open.push(found),
            },
            None => open.push(Value::new(ValueKind::Global(
                id,
                few![Elim::App(vec![field_ty.clone(), field.clone()].into())],
                instance.clone(),
            ))),
        }
    }
    let Some(add) = kernel.signature.builtins().global(Known::PreludeNaturalSum) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let sum = |left: Value, right: Value| {
        Value::new(ValueKind::Global(
            add,
            few![Elim::App(vec![left, right].into())],
            None,
        ))
    };
    let mut rest: Option<Value> = None;
    for part in open.into_iter().rev() {
        rest = Some(match rest {
            None => part,
            Some(after) => sum(part, after),
        });
    }
    let number = Value::new(ValueKind::Nat(closed));
    Ok(Some(match rest {
        None => number,
        Some(rest) => sum(number, rest),
    }))
}

/// What a call of `length`, `content_at` or `contents` of the prelude reads
/// off a list kept as calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Reads {
    Length,
    ContentAt,
    Contents,
}

/// A call of `length`, `content_at` or `contents` of the prelude with its
/// list read first, as each body reads it, and no further than a call of
/// `replicate` or `update`. A closed `replicate(n, e)` is kept as that call
/// and its `n` cells are never made, and so is a write at a closed index
/// over one, to any depth (`lang.md` 2.11). On such a list, in one step and
/// with the rest of the spine run on the result:
///
/// - `length` is `n`;
/// - `content_at` at a closed index is the content the outermost write at
///   that index wrote, or `e` where none did, below `n`, and `.Uninitialized` from
///   `n` on;
/// - `contents` of a closed repeat of `e` is the repeat of `.Initialized(e)`.
///
/// Each is what the body of the prelude computes cell by cell. On any other
/// list the call unfolds through its body with the list as it was read, so
/// the list is not read twice. `None` when the global is none of the three,
/// or is not given all its arguments.
fn repeat_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
    instance: &Instance,
) -> Result<Option<Value>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let Some(reads) = reads_kept(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let (of, list, index) = match (reads, args.as_slice()) {
        (Reads::Length | Reads::Contents, [of, list]) => (of, list, None),
        (Reads::ContentAt, [of, list, index]) => (of, list, Some(index)),
        _ => return Ok(None),
    };
    let list = whnf_to(
        kernel,
        list,
        &[
            builtins.global(Known::PreludeReplicate),
            builtins.global(Known::PreludeUpdate),
        ],
    )?;
    let computed = match kept_list(kernel, &list, true)? {
        Some(kept) => of_kept(kernel, reads, of, &kept, index)?,
        None => None,
    };
    if let Some(computed) = computed {
        step(kernel, Origin::CHECKER)?;
        return replay(kernel, computed, rest, Origin::CHECKER).map(Some);
    }
    let mut read = args.clone();
    if let Some(slot) = read.get_mut(1) {
        *slot = list;
    }
    let mut spine = vec![Elim::App(read)];
    spine.extend(rest.iter().cloned());
    unfold_global(kernel, id, &spine, instance)
}

/// Which of `length`, `content_at` and `contents` this global is: each
/// computes on a list kept as calls with or without a body (`lang.md`
/// 2.11).
fn reads_kept<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<Reads> {
    special(kernel, id).and_then(|special| special.reads)
}

/// [`reads_kept`], read off the table of the names of the library.
fn reads_of(builtins: &lus_term::signature::Builtins, id: GlobalId) -> Option<Reads> {
    if builtins.global(Known::PreludeLength) == Some(id) {
        Some(Reads::Length)
    } else if builtins.global(Known::PreludeContentAt) == Some(id) {
        Some(Reads::ContentAt)
    } else if builtins.global(Known::PreludeContents) == Some(id) {
        Some(Reads::Contents)
    } else {
        None
    }
}

/// A list the checker keeps as calls (`lang.md` 2.11): `replicate(of,
/// count, item)` with a closed `count`, under writes at closed indices.
///
/// # Invariants
///
/// `writes` runs outermost first, so the first write at an index is the one
/// that stands. Its indices may be at or past `count`; [`Kept::below`] is
/// asked below `count` only.
pub(crate) struct Kept {
    /// The type of the copies, `Content(T)` under a write.
    pub(crate) of: Value,
    pub(crate) count: BigUint,
    pub(crate) item: Value,
    /// Each `update(T, _, index, value)`, outermost first, as `(T, index,
    /// value)`.
    pub(crate) writes: Vec<(Value, BigUint, Value)>,
}

impl Kept {
    /// The content at `index`, below the count: what the outermost write at
    /// `index` wrote, or the copy where none did. A write at an index from
    /// the count on changes nothing, as `update` of the prelude does not,
    /// and is never found here.
    ///
    /// # Cost
    ///
    /// A scan of the writes, linear in their number.
    ///
    /// # Called by
    ///
    /// [`of_kept`], `crate::conv::repeats`.
    pub(crate) fn below(&self, index: &BigUint) -> &Value {
        self.writes
            .iter()
            .find(|(_, at, _)| at == index)
            .map_or(&self.item, |(_, _, value)| value)
    }
}

/// `list` read as a list kept as calls; `None` when it is none. `list` is
/// taken as it stands, and the list each write is over is read no further
/// than a call of `replicate` or `update`, or, where `read` is false, taken
/// as it stands too. Only the calls are read, never a cell, so the cost is
/// the number of writes.
///
/// # Cost
///
/// Linear in the number of writes: one [`closed_number`] for each index, and, when
/// `read` is true, one [`whnf_to`] for each list the writes are over. No cell of
/// the list is made.
///
/// # Called by
///
/// [`repeat_rule`], `crate::conv::repeats`.
pub(crate) fn kept_list<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    list: &Value,
    read: bool,
) -> Result<Option<Kept>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let Some(replicate) = builtins.global(Known::PreludeReplicate) else {
        return Ok(None);
    };
    let heads = [Some(replicate), builtins.global(Known::PreludeUpdate)];
    let mut writes = Vec::new();
    let mut at = list.clone();
    loop {
        let ValueKind::Global(head, spine, ..) = at.kind() else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        if *head == replicate {
            let [of, count, item] = args.as_slice() else {
                return Ok(None);
            };
            let Some(count) = closed_number(kernel, count)? else {
                return Ok(None);
            };
            return Ok(Some(Kept {
                of: of.clone(),
                count,
                item: item.clone(),
                writes,
            }));
        }
        if builtins.global(Known::PreludeUpdate) != Some(*head) {
            return Ok(None);
        }
        let [of, inner, index, value] = args.as_slice() else {
            return Ok(None);
        };
        let Some(index) = closed_number(kernel, index)? else {
            return Ok(None);
        };
        writes.push((of.clone(), index, value.clone()));
        at = if read {
            whnf_to(kernel, inner, &heads)?
        } else {
            inner.clone()
        };
    }
}

/// What `reads`, of the element type `of`, gives on the kept list `kept`
/// at `index`, when there is one and it is closed. `None` when the index is
/// not closed, or for `contents` of a list that was written.
fn of_kept<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    reads: Reads,
    of: &Value,
    kept: &Kept,
    index: Option<&Value>,
) -> Result<Option<Value>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    match reads {
        Reads::Length => Ok(Some(Value::new(ValueKind::Nat(kept.count.clone())))),
        Reads::Contents => {
            let (Some(replicate), Some(content), Some(init)) = (
                builtins.global(Known::PreludeReplicate),
                builtins.type_con(Known::PreludeContent),
                builtins.ctor(Known::PreludeContentInitialized),
            ) else {
                return Ok(None);
            };
            if !kept.writes.is_empty() {
                return Ok(None);
            }
            let cell = Value::new(ValueKind::type_con(content, few![of.clone()]));
            let full = Value::new(ValueKind::ctor(init, few![of.clone(), kept.item.clone()]));
            let count = Value::new(ValueKind::Nat(kept.count.clone()));
            Ok(Some(Value::new(ValueKind::Global(
                replicate,
                few![Elim::App(few![cell, count, full])],
                None,
            ))))
        }
        Reads::ContentAt => {
            let Some(index) = index else {
                return Ok(None);
            };
            let Some(index) = closed_number(kernel, index)? else {
                return Ok(None);
            };
            if index < kept.count {
                return Ok(Some(kept.below(&index).clone()));
            }
            Ok(builtins
                .ctor(Known::PreludeContentUninitialized)
                .map(|uninit| Value::new(ValueKind::ctor(uninit, few![of.clone()]))))
        }
    }
}

/// True for `layout` and `rep`, which compute by the rules of `lang.md`
/// 2.10 and have no body.
fn layout_primitive<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    special(kernel, id).is_some_and(|special| special.layout)
}

/// What the rules of evaluation read of a global that one of them computes:
/// a machine extern, a literal builtin, a primitive of layout, or a reader
/// of a list kept as calls. Any other global has none, and unfolds by its
/// body alone.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Special {
    machine: Option<Machine>,
    builtin: Option<Builtin>,
    layout: bool,
    reads: Option<Reads>,
}

/// The entry of `id` in the table of the globals the rules of evaluation
/// compute. What the table of builtins says `id` is, is no read of its own:
/// a run reads the names of the table whole (`lus_term::read_set::start`).
///
/// # Cost
///
/// One lookup.
fn special<'k, S: Terms>(kernel: &'k Kernel<'_, S>, id: GlobalId) -> Option<&'k Special> {
    kernel.specials.get(&id)
}

/// The globals the rules of evaluation compute, each with what they read of
/// it, by the table of the names of the library: the few globals among all
/// that a rule names, so a call of any other global is told so by one
/// lookup.
///
/// # Cost
///
/// A scan of the names of the library for each global they name, once per
/// global: quadratic in the number of names, about ten thousand
/// comparisons, once for each part of a program.
///
/// # Called by
///
/// `crate::Kernel::resume`.
pub(crate) fn specials(builtins: &lus_term::signature::Builtins) -> FxMap<GlobalId, Special> {
    let mut named: Vec<GlobalId> = Vec::new();
    named.extend(builtins.globals(Known::OPERATIONS).into_iter().flatten());
    named.extend(builtins.globals(Known::WRAPPING).into_iter().flatten());
    named.extend(builtins.globals(Known::CHECKED).into_iter().flatten());
    named.extend(builtins.globals(Known::CONVERSIONS).into_iter().flatten());
    named.extend(builtins.globals(Known::NAMED).into_iter().flatten());
    named.extend(builtins.globals(Known::FLOATS).into_iter().flatten());
    named.extend(builtin_names(builtins).into_iter().filter_map(|(id, _)| id));
    named.extend(
        builtins
            .globals([
                Known::PreludeLayoutOf,
                Known::PreludeRepOf,
                Known::PreludeLength,
                Known::PreludeContentAt,
                Known::PreludeContents,
            ])
            .into_iter()
            .flatten(),
    );
    let mut table = FxMap::default();
    for id in named {
        if table.contains_key(&id) {
            continue;
        }
        let special = Special {
            machine: machine_of(builtins, id),
            builtin: builtin_of(builtins, id),
            layout: builtins.global(Known::PreludeLayoutOf) == Some(id)
                || builtins.global(Known::PreludeRepOf) == Some(id),
            reads: reads_of(builtins, id),
        };
        table.insert(id, special);
    }
    table
}

/// True for `lane` of `simd.lus`, which has no body and computes by the
/// rule of `lang.md` 2.10.
fn is_lane<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    kernel.signature.builtins().global(Known::SimdLane) == Some(id)
}

/// A call `lane(sign, width, lanes, v, i)` at a closed `i`, computed on what
/// `splat` and `insert` give, by their statements (`lang.md` 2.10):
///
/// - `lane(splat(x).v, i)` is `pattern(x)`;
/// - `lane(insert(v, k, x, inside).result, i)` is `pattern(x)` where `i` is
///   `natural(k)`, and `lane(v, i)` where it is not, with `natural(k)` closed.
///
/// Each holds only below `count(lanes)` of the call it reads, a closed
/// constructor of `Lanes`. A vector literal is a chain of `insert`s over a
/// `splat`, 63 deep at 64 lanes, so the chain is walked in a loop, one step
/// for each call passed. Where the walk stops at a vector that is no such
/// call, or at one the rule does not read, the result is `lane` of that
/// vector, if an `insert` was passed. `pattern(sign, width, x)` is built
/// with the keys of the call that gave `x`, and unfolds through its body as
/// any call does. `None` when the global is not `lane`, `i` is not closed,
/// or nothing was passed: `lane` is stuck.
fn lane_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    if !is_lane(kernel, id) {
        return Ok(None);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(splat), Some(insert), Some(pattern)) = (
        builtins.global(Known::SimdSplat),
        builtins.global(Known::SimdInsert),
        builtins.global(Known::FixedIntegersPattern),
    ) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let [sign, width, lanes, vector, index] = args.as_slice() else {
        return Ok(None);
    };
    let Some(number) = closed_number(kernel, index)? else {
        return Ok(None);
    };
    // `lane` of a vector the walk reached, at the same keys and index.
    let lane_of = |vector: &Value| {
        let args = few![
            sign.clone(),
            width.clone(),
            lanes.clone(),
            vector.clone(),
            index.clone()
        ];
        Value::new(ValueKind::Global(id, few![Elim::App(args)], None))
    };
    let mut at = vector.clone();
    let mut passed = false;
    let computed = loop {
        let read = whnf(kernel, &at)?;
        let Some(given) = crate::vectors::VectorCall::read(&read, splat, insert) else {
            break passed.then(|| lane_of(&read));
        };
        let below = match crate::size::lane_count(kernel, given.lanes)? {
            Some(count) => number < BigUint::from(count),
            None => false,
        };
        if !below {
            break passed.then(|| lane_of(&read));
        }
        let over = match given.over {
            None => None,
            // `natural` computes on a literal of an unsigned type only.
            Some((inner, k)) => match integers::literal(kernel, k)? {
                Some((ty, bits)) if ty.sign == Sign::Unsigned => {
                    (number != BigUint::from(bits)).then_some(inner)
                }
                _ => break passed.then(|| lane_of(&read)),
            },
        };
        step(kernel, Origin::CHECKER)?;
        if let Some(inner) = over {
            at = inner.clone();
            passed = true;
            continue;
        }
        let args = few![given.sign.clone(), given.width.clone(), given.x.clone()];
        break Some(Value::new(ValueKind::Global(
            pattern,
            few![Elim::App(args)],
            None,
        )));
    };
    match computed {
        Some(computed) => replay(kernel, computed, rest, Origin::CHECKER).map(Some),
        None => Ok(None),
    }
}

/// Which literal rule computes a call of this global, if one does.
fn builtin<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<Builtin> {
    special(kernel, id).and_then(|special| special.builtin)
}

/// Each global a literal rule computes, by the table of the names of the
/// library, with its rule.
fn builtin_names(builtins: &lus_term::signature::Builtins) -> [(Option<GlobalId>, Builtin); 16] {
    [
        (builtins.global(Known::PreludeNaturalSum), Builtin::Add),
        (
            builtins.global(Known::PreludeTruncatedDifference),
            Builtin::Sub,
        ),
        (builtins.global(Known::PreludeHalf), Builtin::Half),
        (builtins.global(Known::PreludePowerOfTwo), Builtin::Pow2),
        (builtins.global(Known::PreludeNaturalProduct), Builtin::Mul),
        (
            builtins.global(Known::PreludeNaturalTotalQuotient),
            Builtin::Div,
        ),
        (
            builtins.global(Known::PreludeNaturalTotalRemainder),
            Builtin::Rem,
        ),
        (builtins.global(Known::PreludeBitwise), Builtin::Bitwise),
        (
            builtins.global(Known::PreludeSignedDifference),
            Builtin::IntDiff,
        ),
        (builtins.global(Known::FixedIntegersNatural), Builtin::Nat),
        (builtins.global(Known::FixedIntegersInteger), Builtin::Int),
        (builtins.global(Known::BytesLowByte), Builtin::LowByte),
        (builtins.global(Known::BytesValue), Builtin::ByteValue),
        (builtins.global(Known::FloatsBitsOf), Builtin::BitsOf),
        (
            builtins.global(Known::PreludeNaturalLessOrEqual),
            Builtin::AtMost,
        ),
        (builtins.global(Known::PreludeNaturalLess), Builtin::Below),
    ]
}

/// Which literal rule computes a call of this global, if one does, read off
/// the table of the names of the library.
fn builtin_of(builtins: &lus_term::signature::Builtins, id: GlobalId) -> Option<Builtin> {
    builtin_names(builtins)
        .iter()
        .find(|(global, _)| *global == Some(id))
        .map(|&(_, which)| which)
}

/// A call of a builtin whose arguments read as closed numbers, or as a
/// literal for `natural` and `integer`, computed in binary (`lang.md` 2.11), with
/// the rest of the spine run on the result. `None` when the global is none
/// of those builtins or an argument is not closed: the call then unfolds
/// through its body, when it has one.
fn literal_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = builtin(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(value) = compute(kernel, which, args)? else {
        return Ok(None);
    };
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
}

/// A builtin on its arguments, when each reads as a closed number, or as a
/// literal of an integer type for `natural` and `integer`. The rule is one step.
///
/// `truncated_difference` truncates at zero. `natural_total_quotient` by zero is zero and `natural_total_remainder` by zero is the
/// dividend. `natural` and `integer` read their last argument: the ones before it
/// are the keys of its type, which the literal has itself. `natural` computes on
/// a literal of an unsigned type only.
fn compute<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    which: Builtin,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let number = |n: BigUint| Some(Value::new(ValueKind::Nat(n)));
    let computed = match (which, args) {
        (Builtin::Nat, [.., machine]) => match integers::literal(kernel, machine)? {
            Some((ty, bits)) if ty.sign == Sign::Unsigned => number(BigUint::from(bits)),
            _ => None,
        },
        (Builtin::Int, [.., machine]) => match integers::literal(kernel, machine)? {
            Some((ty, bits)) => integers::int_value(kernel, &integers::number(ty, bits)),
            None => None,
        },
        // `bits_of` of a float literal is its bits (`lang.md` 2.11).
        (Builtin::BitsOf, [_, x]) => crate::floats::float_literal(kernel, x)?
            .and_then(|(_, bits)| number(BigUint::from(bits))),
        (Builtin::Half, [of]) => closed_number(kernel, of)?.and_then(|n| number(n >> 1u32)),
        // The lowest byte of a closed number is the `u8` of it modulo 256
        // (`lang.md` 3.5).
        (Builtin::LowByte, [of]) => closed_number(kernel, of)?.map(|n| {
            let low = (n % BigUint::from(256u32))
                .iter_u64_digits()
                .next()
                .unwrap_or(0);
            let ty = lus_term::integer::IntegerType {
                sign: Sign::Unsigned,
                width: lus_term::integer::Width::W8,
            };
            Value::new(ValueKind::Integer(ty, low))
        }),
        // The number of a byte that is a number (`lang.md` 3.5).
        (Builtin::ByteValue, [byte]) => {
            let number = kernel.signature.builtins().global(Known::BytesNumber);
            let byte = whnf(kernel, byte)?;
            match byte.kind() {
                ValueKind::Global(head, spine, ..) if Some(*head) == number => {
                    match spine.as_slice() {
                        [Elim::App(inner)] if inner.len() == 1 => {
                            let digit = whnf(kernel, &inner[0])?;
                            matches!(digit.kind(), ValueKind::Integer(..)).then_some(digit)
                        }
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        (Builtin::Pow2, [width]) => match closed_number(kernel, width)? {
            Some(width) => match u32::try_from(&width) {
                Ok(width) if width <= MAX_POW2 => number(BigUint::from(1u32) << width),
                _ => return Err(kernel.refuse(Origin::CHECKER, Why::Limit)),
            },
            None => None,
        },
        (
            Builtin::Add
            | Builtin::Sub
            | Builtin::Mul
            | Builtin::Div
            | Builtin::Rem
            | Builtin::IntDiff,
            [a, b],
        ) => {
            let Some(a) = closed_number(kernel, a)? else {
                return Ok(None);
            };
            let Some(b) = closed_number(kernel, b)? else {
                return Ok(None);
            };
            let zero = BigUint::ZERO;
            match which {
                Builtin::Add => number(a + b),
                Builtin::Sub if a >= b => number(a - b),
                Builtin::Sub => number(zero),
                Builtin::Mul => number(a * b),
                Builtin::Div if b == zero => number(zero),
                Builtin::Div => number(a / b),
                Builtin::Rem if b == zero => number(a),
                Builtin::Rem => number(a % b),
                _ => integers::int_value(kernel, &(BigInt::from(a) - BigInt::from(b))),
            }
        }
        // `NaturalLessOrEqual` recurses on `.Successor` of both numbers, and
        // `NaturalLess` is it of the successor: at two closed numbers each is
        // `Unit` or `Empty`, compared in binary (`lang.md` 3.1), so a bound
        // such as `n < 4096` costs one step and not one for each unit.
        // Where a side is not closed, a closed offset that both sides carry
        // is taken off them in one step, which the recursion would take one
        // unit at a time.
        (Builtin::AtMost | Builtin::Below, [a, b]) => {
            match (closed_number(kernel, a)?, closed_number(kernel, b)?) {
                (Some(a), Some(b)) => {
                    let holds = match which {
                        Builtin::AtMost => a <= b,
                        _ => a < b,
                    };
                    let known = match holds {
                        true => Known::PreludeUnit,
                        false => Known::PreludeEmpty,
                    };
                    kernel
                        .signature
                        .builtins()
                        .type_con(known)
                        .map(|id| Value::new(ValueKind::type_con(id, Few::new())))
                }
                _ => common_offset(kernel, which, a, b)?,
            }
        }
        (Builtin::Bitwise, [op, width, a, b]) => {
            let Some(op) = integers::bitwise_op(kernel, op)? else {
                return Ok(None);
            };
            let Some(width) = closed_number(kernel, width)? else {
                return Ok(None);
            };
            let Some(a) = closed_number(kernel, a)? else {
                return Ok(None);
            };
            let Some(b) = closed_number(kernel, b)? else {
                return Ok(None);
            };
            let all = match op {
                integers::Bits::And => a & b,
                integers::Bits::Or => a | b,
                integers::Bits::Xor => a ^ b,
            };
            // The low `width` bits. A width past the bits of the number
            // cuts nothing, so no mask that wide is built.
            let low = match u64::try_from(&width) {
                Ok(width) if width < all.bits() => all & ((BigUint::from(1u32) << width) - 1u32),
                _ => all,
            };
            number(low)
        }
        _ => None,
    };
    if computed.is_some() {
        step(kernel, Origin::CHECKER)?;
    }
    Ok(computed)
}

/// `NaturalLessOrEqual(a, b)`, with `which` `AtMost`, or `NaturalLess(a, b)`,
/// where both sides carry a closed offset, with the common part taken off
/// both in one step (`lang.md` 2.11): `k + x <= j + y` is `x <= (j - k) + y`
/// where `j >= k`, and `(k - j) + x <= y` otherwise. It is the proposition
/// that `min(k, j)` steps of the recursion of the order reach, in binary, and
/// no new equation. An offset is a tower of `.Successor`, or a closed first
/// argument of `natural_sum`, which recurses on its first number and so
/// unfolds to that tower; the second argument is no offset. `None` where a
/// side carries none: the call unfolds as any other.
///
/// # Cost
///
/// One walk down each side through its offsets, with a [`whnf_to`] and at
/// most one [`closed_number`] at each, and one value built for each side.
fn common_offset<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    which: Builtin,
    a: &Value,
    b: &Value,
) -> Result<Option<Value>, Refusal> {
    let (left_base, left_offset) = offset_of(kernel, a)?;
    let (right_base, right_offset) = offset_of(kernel, b)?;
    let common = std::cmp::min(&left_offset, &right_offset).clone();
    if common == BigUint::ZERO {
        return Ok(None);
    }
    let builtins = kernel.signature.builtins();
    let order = match which {
        Builtin::AtMost => builtins.global(Known::PreludeNaturalLessOrEqual),
        _ => builtins.global(Known::PreludeNaturalLess),
    };
    let (Some(order), Some(add)) = (order, builtins.global(Known::PreludeNaturalSum)) else {
        return Ok(None);
    };
    let left = with_offset(add, left_base, left_offset - &common);
    let right = with_offset(add, right_base, right_offset - &common);
    Ok(Some(Value::new(ValueKind::Global(
        order,
        few![Elim::App(few![left, right])],
        None,
    ))))
}

/// What a number is past its closed offset, and the offset: `x` and `k` for
/// `natural_sum(k, x)` with `k` closed, for a tower of `.Successor` over `x`,
/// and for a mix of the two; no base for a closed number.
///
/// # Cost
///
/// A [`whnf_to`] that stops at a sum for each offset peeled, and one
/// [`closed_number`] for each sum.
fn offset_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<(Option<Value>, BigUint), Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let add = builtins.global(Known::PreludeNaturalSum);
    let zero = builtins.ctor(Known::PreludeNaturalZero);
    let succ = builtins.ctor(Known::PreludeNaturalSuccessor);
    let mut offset = BigUint::ZERO;
    let mut current = value.clone();
    loop {
        let forced = whnf_to(kernel, &current, &[add])?;
        match forced.kind() {
            ValueKind::Nat(number) => return Ok((None, offset + number)),
            ValueKind::Ctor(id, args, ..) if Some(*id) == zero && args.is_empty() => {
                return Ok((None, offset));
            }
            ValueKind::Ctor(id, args, ..) if Some(*id) == succ => match args.as_slice() {
                [only] => {
                    offset += 1u32;
                    current = only.clone();
                }
                _ => return Ok((Some(current), offset)),
            },
            ValueKind::Global(id, spine, ..) if Some(*id) == add => {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok((Some(current), offset));
                };
                let [one, other] = args.as_slice() else {
                    return Ok((Some(current), offset));
                };
                // `natural_sum` recurses on its first number, so only a closed
                // first number unfolds to a tower of `.Successor`.
                let Some(number) = closed_number(kernel, one)? else {
                    return Ok((Some(current), offset));
                };
                offset += number;
                current = other.clone();
            }
            _ => return Ok((Some(current), offset)),
        }
    }
}

/// A number with a closed offset put back: `natural_sum(offset, base)`, the
/// closed number first, which unfolds to the tower of `.Successor` over the
/// base; the base alone where the offset is zero; and the offset alone where
/// there is no base.
fn with_offset(add: GlobalId, base: Option<Value>, offset: BigUint) -> Value {
    let number = Value::new(ValueKind::Nat(offset));
    match base {
        None => number,
        Some(base) if matches!(number.kind(), ValueKind::Nat(n) if *n == BigUint::ZERO) => base,
        Some(base) => Value::new(ValueKind::Global(
            add,
            few![Elim::App(few![number, base])],
            None,
        )),
    }
}

/// The number `value` stands for when it reads as a closed number: a `Natural`
/// literal, `zero`, `successor` of a closed number, a call of a builtin of `Natural`
/// on closed numbers, `natural` of a literal, or anything else whose weak head
/// normal form is one of those. Anything else is `None`.
///
/// The walk peels and computes. It never unfolds a builtin through its
/// body, which counts in unary: that is what keeps a sum of a big literal
/// and a constant one step, and `power_of_two(bits(.Bits64))` one number (`lang.md`
/// 2.11).
///
/// # Cost
///
/// Peels the `successor` layers in a loop, one step for each, so linear in the
/// length of the chain and with no stack. A call of a builtin is one
/// [`compute`] on its arguments, each read by [`closed_number`] again, and the
/// arithmetic is on the bits of the number: `power_of_two` builds at most `MAX_POW2` bits.
/// Any other call that [`reducible`] says can change costs one [`whnf`].
///
/// # Mirrors
///
/// `lus_core::eval::closed_number`, the closed number a value reads as,
/// `lang.md` 2.11.
///
/// # Called by
///
/// `crate::size::array_layout`, [`kept_list`], [`compute`].
pub(crate) fn closed_number<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<BigUint>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_closed(kernel, value);
    leave(kernel);
    found
}

fn read_closed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<BigUint>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    // The `successor`s peeled so far. They are counted in a loop, so a long chain
    // costs no stack.
    let mut peeled = BigUint::ZERO;
    let mut at = value.clone();
    loop {
        // What was found of a value before is not found again: a value
        // shared by many others is read once.
        if let Some(known) = at.known_normal() {
            at = known;
        }
        let next = match at.kind() {
            ValueKind::Nat(number) => return Ok(Some(number + peeled)),
            ValueKind::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
            {
                return Ok(Some(peeled));
            }
            ValueKind::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) =>
            {
                match args.as_slice() {
                    [pred] => {
                        peeled += 1u32;
                        pred.clone()
                    }
                    _ => return Ok(None),
                }
            }
            ValueKind::Global(id, spine, ..) => {
                // A builtin with more waiting on it than its arguments, a
                // `match` on what it computes among them, is read by `whnf`
                // below, which computes it and runs the rest on the number.
                if let Some(which) = builtin(kernel, *id)
                    && let [Elim::App(args)] = spine.as_slice()
                {
                    let (computed, reads) =
                        lus_term::read_set::capture(|| compute(kernel, which, args));
                    let computed = computed?;
                    if let Some(computed) = &computed {
                        at.keep_normal(computed, reads);
                    }
                    return Ok(match computed {
                        Some(computed) => match computed.kind() {
                            ValueKind::Nat(number) => Some(number + peeled),
                            _ => None,
                        },
                        None => None,
                    });
                }
                // Any other call is read by what it computes to: a constant,
                // `bits` of a width, a function of the program on closed
                // arguments.
                if !reducible(kernel, &at) {
                    return Ok(None);
                }
                let unfolded = whnf(kernel, &at)?;
                // A global left by `whnf` is stuck: an axiom, an opaque
                // definition, or a builtin on what is not closed. So the walk
                // never reads the same call twice.
                if matches!(unfolded.kind(), ValueKind::Global(..)) {
                    return Ok(None);
                }
                unfolded
            }
            // A loop or a local function called on closed arguments, `self`
            // of a definition among them, is read by what it computes to
            // (`lang.md` 1.3, 2.14). One `whnf` leaves no call of a `Fix`
            // that could still turn.
            ValueKind::Fix(..) if reducible(kernel, &at) => {
                let unfolded = whnf(kernel, &at)?;
                if matches!(unfolded.kind(), ValueKind::Fix(..)) {
                    return Ok(None);
                }
                unfolded
            }
            _ => return Ok(None),
        };
        at = next;
    }
}

// ---- the equations of the machine externs ------------------------------------

/// The externs of `fixed_integers.lus` that reduce on literals to the value their
/// equation names (`lang.md` 2.11, 2.15). Every other extern has no equation
/// and never reduces.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Machine {
    /// An operation an operator stands for, declared once for the eight
    /// integer types (`lang.md` 2.12).
    Operation(Operation),
    /// A wrapping form: the sum, the difference or the product modulo
    /// `power_of_two` of the width (`lang.md` 2.11).
    Wrapping(Operation),
    /// A checked form: `.Ok` of what its operator gives where the literals
    /// satisfy what the operator owes.
    Checked(Operation),
    /// A conversion from one integer type to another.
    Conversion(Conversion),
    /// An operation a program calls by name that is no wrapping or
    /// checked form: on bits, an order, or arithmetic in two words.
    Named(Named),
    /// An operation of `floats.lus` that gives a float or an integer.
    Float(FloatOp),
}

/// The three conversions of `fixed_integers.lus` (`lang.md` 2.11).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Conversion {
    /// `convert`: the value, where the target holds it.
    Exact,
    /// `checked_convert`: `.Some` of the value where the target holds it,
    /// and `.None` where it does not.
    Checked,
    /// `wrapping_convert`: the value modulo `power_of_two` of the width of the target.
    Wrap,
}

/// The operations that have a checked form, in the order the library names
/// the forms and the proofs of their `.Error` (`lang.md` 2.11).
const CHECKED: [Operation; 7] = [
    Operation::Add,
    Operation::Sub,
    Operation::Mul,
    Operation::Div,
    Operation::Rem,
    Operation::Shl,
    Operation::Shr,
];

/// Which machine extern this global is, when the library named it.
///
/// # Cost
///
/// One lookup in the table the kernel keeps of the globals a rule computes.
///
/// # Called by
///
/// [`reducible`], [`machine_rule`], `crate::strict::Machine::call_global`.
pub fn machine<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<Machine> {
    special(kernel, id).and_then(|special| special.machine)
}

/// [`machine`], read off the table of the names of the library.
fn machine_of(builtins: &lus_term::signature::Builtins, id: GlobalId) -> Option<Machine> {
    let named = |global: &Option<GlobalId>| *global == Some(id);
    let named_float = named;
    let arithmetic = [Operation::Add, Operation::Sub, Operation::Mul];
    let conversions = [Conversion::Exact, Conversion::Checked, Conversion::Wrap];
    let operation = Operation::ALL
        .into_iter()
        .zip(builtins.globals(Known::OPERATIONS))
        .find(|(_, global)| named(global))
        .map(|(operation, _)| Machine::Operation(operation));
    let wrapping = || {
        let at = builtins.globals(Known::WRAPPING).iter().position(named)?;
        arithmetic.get(at).copied().map(Machine::Wrapping)
    };
    let checked = || {
        let at = builtins.globals(Known::CHECKED).iter().position(named)?;
        CHECKED.get(at).copied().map(Machine::Checked)
    };
    let conversion = || {
        let at = builtins
            .globals(Known::CONVERSIONS)
            .iter()
            .position(named)?;
        conversions.get(at).copied().map(Machine::Conversion)
    };
    let named = || {
        let at = builtins.globals(Known::NAMED).iter().position(named)?;
        Named::ALL.get(at).copied().map(Machine::Named)
    };
    // `from_bits` of a literal is a float literal: it has no equation. A
    // test or a comparison gives a `Decision`, as `less` does.
    let float = || {
        let at = builtins
            .globals(Known::FLOATS)
            .iter()
            .position(named_float)?;
        FloatOp::ALL
            .get(at)
            .copied()
            .filter(|op| *op != FloatOp::FromBits)
            .map(Machine::Float)
    };
    operation
        .or_else(wrapping)
        .or_else(checked)
        .or_else(conversion)
        .or_else(named)
        .or_else(float)
}

/// A call of a machine extern whose integers read as literals, reduced to the
/// value its equation names, with the rest of the spine run on it. `None`
/// when the global is no such extern, or the call has no equation that
/// applies: an integer that is not a literal, or a precondition that the
/// literals break.
fn machine_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    spine: &[Elim],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = machine(kernel, id) else {
        return Ok(None);
    };
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(value) = equation(kernel, which, id, args)? else {
        return Ok(None);
    };
    step(kernel, Origin::CHECKER)?;
    replay(kernel, value, rest, Origin::CHECKER).map(Some)
}

/// The value the equation of the machine extern `id`, which is `which`,
/// names on `arguments` (`lang.md` 2.11, 2.15), or `None` when the call has no
/// equation that applies. Whether a call reduces is read off signatures,
/// never off a body.
///
/// # Cost
///
/// Dispatches to one of the equations of [`crate::integers`] or
/// [`crate::floats::float`]; the cost is that function's, which reads
/// each literal argument once.
///
/// # Mirrors
///
/// `lus_core::eval::machine_call`, the equation of a machine extern on
/// literals, `lang.md` 2.15.
///
/// # Called by
///
/// [`machine_rule`], `crate::strict::Machine::call_global`.
pub fn equation<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    which: Machine,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    match which {
        Machine::Operation(operation) => integers::operation(kernel, operation, id, args),
        Machine::Wrapping(operation) => integers::wrapping(kernel, operation, id, args),
        Machine::Checked(operation) => integers::checked(kernel, operation, id, args),
        Machine::Conversion(conversion) => integers::conversion(kernel, conversion, id, args),
        Machine::Named(named) => integers::named(kernel, named, id, args),
        Machine::Float(op) => crate::floats::float(kernel, op, id, args),
    }
}

/// The proofs the equations of the machine externs give on literals, one
/// decided hole of `Builtins.equations` each (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hole {
    /// `less(a, b)` is `.Yes` of it when `a < b`.
    LtYes,
    /// `less(a, b)` is `.No` of it when `a >= b`.
    LtNo,
    /// `less_or_equal(a, b)` is `.Yes` of it when `a <= b`.
    LeYes,
    /// `less_or_equal(a, b)` is `.No` of it when `a > b`.
    LeNo,
    /// `equal(a, b)` is `.No` of it when `a != b`.
    EqNo,
    /// `not_equal(a, b)` is `.Yes` of it when `a != b`.
    NeYes,
    /// `not_equal(a, b)` is `.No` of it when `a == b`.
    NeNo,
    /// The checked form of that operation is `.Error` of it when the two
    /// literals break what the operator owes (`lang.md` 2.11).
    Misses(Operation),
    /// That comparison of `floats.lus` is `.Yes` of it when its claim holds
    /// of two float literals.
    FloatYes(FloatOp),
    /// That test or comparison of `floats.lus` is `.No` of it when its claim
    /// does not hold of float literals.
    FloatNo(FloatOp),
}

/// Which proof of an equation the decided hole `id` is, when it is one.
///
/// # Cost
///
/// Constant time: a few comparisons and one scan of the seven checked forms.
///
/// # Called by
///
/// `crate::typing::decided_type`, `crate::typing::app_type`,
/// `crate::conv::decided_goal`.
pub fn equation_hole<S: Terms>(kernel: &Kernel<'_, S>, id: DecidedId) -> Option<Hole> {
    let equations = kernel.signature.builtins().equations();
    let known = [
        (equations.lt_yes, Hole::LtYes),
        (equations.lt_no, Hole::LtNo),
        (equations.le_yes, Hole::LeYes),
        (equations.le_no, Hole::LeNo),
        (equations.eq_no, Hole::EqNo),
        (equations.ne_yes, Hole::NeYes),
        (equations.ne_no, Hole::NeNo),
    ];
    let misses = || {
        let at = equations.misses.iter().position(|hole| *hole == Some(id))?;
        CHECKED.get(at).copied().map(Hole::Misses)
    };
    let float_yes = || {
        let at = equations
            .float_yes
            .iter()
            .position(|hole| *hole == Some(id))?;
        FloatOp::COMPARISONS.get(at).copied().map(Hole::FloatYes)
    };
    let float_no = || {
        let at = equations
            .float_no
            .iter()
            .position(|hole| *hole == Some(id))?;
        FloatOp::DECIDED.get(at).copied().map(Hole::FloatNo)
    };
    known
        .iter()
        .find(|(hole, _)| *hole == Some(id))
        .map(|&(_, which)| which)
        .or_else(misses)
        .or_else(float_yes)
        .or_else(float_no)
}

/// The proof the `.Error` of the checked form of `operation` holds: the
/// decided hole the library names for it, or `None` when it names none.
///
/// # Called by
///
/// [`crate::integers::checked`].
pub(crate) fn misses_hole<S: Terms>(
    kernel: &Kernel<'_, S>,
    operation: Operation,
) -> Option<DecidedId> {
    let at = CHECKED.iter().position(|each| *each == operation)?;
    let misses = kernel.signature.builtins().equations().misses;
    misses.get(at).copied().flatten()
}

/// The extern whose equation gives the proof `hole`, when the proof is
/// applied to `count` arguments: four, the two keys first, as an operation
/// or a checked form of the eight types takes them (`lang.md` 2.11).
///
/// # Cost
///
/// Constant time: a fixed scan of the operations.
///
/// # Called by
///
/// [`hole_type`], `crate::typing::equation_proof_type`.
pub fn hole_extern<S: Terms>(kernel: &Kernel<'_, S>, hole: Hole, count: usize) -> Option<GlobalId> {
    let builtins = kernel.signature.builtins();
    let of = |operation: Operation| {
        Operation::ALL
            .into_iter()
            .zip(builtins.globals(Known::OPERATIONS))
            .find(|(one, _)| *one == operation)
            .and_then(|(_, global)| global)
    };
    let float = |op: FloatOp| match count == op.keys() + op.operands() {
        true => builtins.global(op.known()),
        false => None,
    };
    match hole {
        Hole::FloatYes(op) | Hole::FloatNo(op) => return float(op),
        _ if count != 4 => return None,
        _ => {}
    }
    match hole {
        Hole::LtYes | Hole::LtNo => of(Operation::Lt),
        Hole::LeYes | Hole::LeNo => of(Operation::Le),
        Hole::EqNo => of(Operation::Eq),
        Hole::NeYes | Hole::NeNo => of(Operation::Ne),
        Hole::Misses(operation) => {
            let at = CHECKED.iter().position(|each| *each == operation)?;
            builtins.globals(Known::CHECKED).get(at).copied().flatten()
        }
        Hole::FloatYes(_) | Hole::FloatNo(_) => None,
    }
}

/// The operands of `arguments` an equation of `hole` reads: the last two, or of
/// a hole of `floats.lus` the ones after the keys of its extern.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// `crate::typing::equation_proof_type`.
pub fn hole_operands(hole: Hole, count: usize) -> usize {
    match hole {
        Hole::FloatYes(op) | Hole::FloatNo(op) => op.keys().min(count),
        _ => count.saturating_sub(2),
    }
}

/// The type of the proof `hole` applied to `arguments`, whose last two are the
/// literals `a` and `b`: the field of the answer the equation gives at
/// them, read off the extern's own result type (`lang.md` 2.15). The kernel
/// decides the equation first: `None` when an argument is no literal, when
/// the literals do not satisfy the equation, so that the proof would state
/// what is false, or when the extern is not declared as `fixed_integers.lus`
/// declares it.
///
/// # Cost
///
/// Reads the literals once, then one [`result_type`] of the extern, and one
/// [`only_field_type`] or [`sum_or_not`] on it: each a few evaluations and
/// reductions of types of the extern's own declaration, whose size does not
/// depend on the program.
///
/// # Called by
///
/// `crate::typing::equation_proof_type`, `crate::conv::decided_goal`.
pub fn hole_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    hole: Hole,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some(id) = hole_extern(kernel, hole, args.len()) else {
        return Ok(None);
    };
    // The claim of a float hole is read off its type below: it holds where
    // the definitions of `floats.lus` compute it to hold (`lang.md` 2.11).
    let holds = match hole {
        Hole::FloatYes(_) | Hole::FloatNo(_) => true,
        _ => {
            let Some((ty, a, b)) = integers::operands(kernel, args)? else {
                return Ok(None);
            };
            match hole {
                Hole::LtYes => a < b,
                Hole::LtNo => a >= b,
                Hole::LeYes => a <= b,
                Hole::LeNo => a > b,
                Hole::EqNo => a != b,
                Hole::NeYes => a != b,
                Hole::NeNo => a == b,
                Hole::Misses(operation) => integers::misses(operation, ty, a, b),
                Hole::FloatYes(_) | Hole::FloatNo(_) => false,
            }
        }
    };
    if !holds {
        return Ok(None);
    }
    let Some(result) = result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let decided = |kernel: &mut Kernel<'_, S>, yes: bool| match decision(kernel, &result) {
        Some((params, one, other)) => {
            only_field_type(kernel, if yes { one } else { other }, &params)
        }
        None => Ok(None),
    };
    match hole {
        Hole::FloatYes(_) | Hole::FloatNo(_) => {
            let Some(claim) = decided(kernel, matches!(hole, Hole::FloatYes(_)))? else {
                return Ok(None);
            };
            let holds = crate::closed::decide(kernel, &claim)? == Some(true);
            Ok(holds.then_some(claim))
        }
        Hole::LtYes | Hole::LeYes | Hole::NeYes => decided(kernel, true),
        Hole::LtNo | Hole::LeNo | Hole::EqNo | Hole::NeNo => decided(kernel, false),
        Hole::Misses(_) => Ok(sum_or_not(kernel, &result)?.map(|(_, _, (_, error))| error)),
    }
}

/// The result type of the extern `id` at `arguments`, in weak head normal form, or
/// `None` when its type is not a function of that many binders.
///
/// # Cost
///
/// One [`declared_type`], two [`whnf`], one [`binder_count`] and one [`open`].
///
/// # Mirrors
///
/// `lus_core::eval::result_type`, the result type of an extern at its
/// arguments, `lang.md` 2.15.
///
/// # Called by
///
/// [`hole_type`], [`crate::integers::operation`],
/// [`crate::integers::wrapping`], [`crate::integers::named`].
pub(crate) fn result_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    if kernel.signature.global(id).is_none() {
        return Ok(None);
    }
    let ty = declared_type(kernel, id, Origin::CHECKER)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(None);
    };
    if binder_count(kernel, telescope, Origin::CHECKER)? != args.len() {
        return Ok(None);
    }
    let result = open(kernel, closure, args, Origin::CHECKER)?;
    whnf(kernel, &result).map(Some)
}

/// The pair of `first` and `.Reflexivity`, when `ty` is a tuple type of two fields
/// whose second, at `first`, is an equality whose sides convert.
///
/// # Cost
///
/// One [`binders`], one [`binder_type`], one [`whnf`] and one [`refl_of`].
///
/// # Called by
///
/// [`crate::integers::operation`], [`crate::integers::wrapping`],
/// [`crate::integers::checked`], [`crate::integers::conversion`].
pub(crate) fn refl_pair<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    first: Value,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let [_, second] = list.as_slice() else {
        return Ok(None);
    };
    let equality = binder_type(kernel, telescope, second, std::slice::from_ref(&first))?;
    let equality = whnf(kernel, &equality)?;
    Ok(refl_of(kernel, &equality)?.map(|refl| Value::new(ValueKind::Tuple(few![first, refl]))))
}

/// The tuple of `firsts` and `.Reflexivity`, when `ty` is a tuple type of one more
/// field than `firsts` whose last, at them, is an equality whose sides
/// convert: `(low, high, .Reflexivity)` of `wide_product`.
///
/// # Cost
///
/// One [`binders`], one [`binder_type`], one [`whnf`] and one [`refl_of`].
///
/// # Called by
///
/// [`crate::integers::named`].
pub(crate) fn refl_tuple<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    firsts: Vec<Value>,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let Some((last, before)) = list.split_last() else {
        return Ok(None);
    };
    if before.len() != firsts.len() {
        return Ok(None);
    }
    let equality = binder_type(kernel, telescope, last, &firsts)?;
    let equality = whnf(kernel, &equality)?;
    let Some(refl) = refl_of(kernel, &equality)? else {
        return Ok(None);
    };
    let mut fields: Few<Value> = firsts.into_iter().collect();
    fields.push(refl);
    Ok(Some(Value::new(ValueKind::Tuple(fields))))
}

/// `.Reflexivity` of the equality `ty`, when `ty` is the prelude's `Equal` and its one
/// constructor, at the parameters of `ty`, has the indices of `ty`: the sides
/// convert.
///
/// # Cost
///
/// One [`eval`] and one [`crate::conv::conv`] for each index of the equality,
/// and a copy of the parameters.
///
/// # Mirrors
///
/// `lus_core::eval::refl_of`, the reflexivity proof of an equality whose sides
/// convert, `lang.md` 2.15.
///
/// # Called by
///
/// [`refl_pair`], [`refl_tuple`], [`decide_same`],
/// `crate::strict::cells::Machine::cell_equation`.
pub(crate) fn refl_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::TypeCon(eq, args, ..) = ty.kind() else {
        return Ok(None);
    };
    if kernel.signature.builtins().type_con(Known::PreludeEqual) != Some(*eq) {
        return Ok(None);
    }
    let Some(decl) = kernel.signature.type_con(*eq) else {
        return Ok(None);
    };
    let &[refl] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    let Some(ctor) = kernel.signature.ctor(refl).copied() else {
        return Ok(None);
    };
    if kernel.store.telescope_len(ctor.own_fields) != 0 {
        return Ok(None);
    }
    let (Some(taken), Some(indices)) = (args.get(..params), args.get(params..)) else {
        return Ok(None);
    };
    let wanted = kernel.store.terms(ctor.own_result_indices);
    if wanted.len() != indices.len() {
        return Ok(None);
    }
    let env = Env::new().extend(taken);
    for (&index, given) in wanted.iter().zip(indices) {
        let index = eval(kernel, &env, index)?;
        if !crate::conv::conv(kernel, Lvl(0), &index, given)? {
            return Ok(None);
        }
    }
    Ok(Some(Value::new(ValueKind::ctor(
        refl,
        taken.to_vec().into(),
    ))))
}

/// One constructor of one field, with the type of that field at the
/// parameters, in weak head normal form.
pub(crate) type Answer = (CtorId, Value);

/// A type former of two constructors of one field each and no index, applied
/// in `ty`: its parameters as given, and each constructor with its field's
/// type at them.
///
/// # Cost
///
/// Two [`eval`] and two [`whnf`]: one for the type of each field.
///
/// # Called by
///
/// [`sum_or_not`].
pub(crate) fn two_answers<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<(Vec<Value>, Answer, Answer)>, Refusal> {
    let ValueKind::TypeCon(former, args, ..) = ty.kind() else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(*former) else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    let indices = kernel.store.telescope_len(decl.own_indices);
    let (&[one, other], 0) = (decl.ctors.as_slice(), indices) else {
        return Ok(None);
    };
    let Some(taken) = args.get(..params) else {
        return Ok(None);
    };
    let env = Env::new().extend(taken);
    let mut answers = Vec::with_capacity(2);
    for ctor in [one, other] {
        let field = kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| kernel.store.telescope(decl.own_fields))
            .and_then(|list| match list {
                [field] => Some(*field),
                _ => None,
            });
        let Some(field) = field else {
            return Ok(None);
        };
        let field_ty = eval(kernel, &env, field.ty)?;
        answers.push((ctor, whnf(kernel, &field_ty)?));
    }
    let mut answers = answers.into_iter();
    match (answers.next(), answers.next()) {
        (Some(first), Some(second)) => Ok(Some((taken.to_vec(), first, second))),
        _ => Ok(None),
    }
}

/// The decision `ty`: its parameters, then `.Yes`, the constructor whose
/// field is the proposition, the one parameter of `ty`, and `.No`, the other.
/// Which is which is read off the declaration of the type former: the field
/// of `.Yes` is written as the parameter itself. So nothing is evaluated or
/// unfolded to tell them apart.
fn decision<S: Terms>(kernel: &Kernel<'_, S>, ty: &Value) -> Option<(Vec<Value>, CtorId, CtorId)> {
    let ValueKind::TypeCon(former, args, ..) = ty.kind() else {
        return None;
    };
    let store = kernel.store;
    let decl = kernel.signature.type_con(*former)?;
    let (&[one, other], 1, 0) = (
        decl.ctors.as_slice(),
        store.telescope_len(decl.own_params),
        store.telescope_len(decl.own_indices),
    ) else {
        return None;
    };
    let params = args.get(..1)?;
    let states = |ctor: CtorId| -> Option<bool> {
        let fields = kernel.signature.ctor(ctor)?.own_fields;
        let [field] = store.telescope(fields)? else {
            return None;
        };
        Some(store.term(field.ty) == Some(Term::Var(lus_term::ids::Ix(0))))
    };
    match (states(one)?, states(other)?) {
        (true, false) => Some((params.to_vec(), one, other)),
        (false, true) => Some((params.to_vec(), other, one)),
        _ => None,
    }
}

/// Whether the claim of the decision `ty` holds, computed from the
/// definitions it names: `Some(true)` where the field of its `.Yes` holds,
/// `Some(false)` where it is refuted, and `None` where computing tells
/// neither (`lang.md` 3.1).
///
/// # Cost
///
/// One [`only_field_type`] and one [`crate::closed::decide`] of the claim.
///
/// # Called by
///
/// [`crate::floats::float`].
pub(crate) fn claim_holds<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<bool>, Refusal> {
    let Some((params, yes, _)) = decision(kernel, ty) else {
        return Ok(None);
    };
    let Some(claim) = only_field_type(kernel, yes, &params)? else {
        return Ok(None);
    };
    crate::closed::decide(kernel, &claim)
}

/// The type of the one field of `ctor`, at the parameters `params` of its
/// type, in weak head normal form.
fn only_field_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ctor: CtorId,
    params: &[Value],
) -> Result<Option<Value>, Refusal> {
    let field = kernel
        .signature
        .ctor(ctor)
        .and_then(|decl| kernel.store.telescope(decl.own_fields))
        .and_then(|list| match list {
            [field] => Some(field.ty),
            _ => None,
        });
    let Some(field) = field else {
        return Ok(None);
    };
    let ty = eval(kernel, &Env::new().extend(params), field)?;
    whnf(kernel, &ty).map(Some)
}

/// `.Yes(proof)` when `holds`, `.No(proof)` otherwise, of the decision `ty`,
/// or `None` when there is no proof to put in it.
///
/// # Cost
///
/// Constant, and a copy of the parameters of `ty`.
///
/// # Called by
///
/// [`crate::integers::operation`].
pub(crate) fn decide<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    holds: bool,
    proof: Option<Value>,
) -> Result<Option<Value>, Refusal> {
    let (Some((params, yes, no)), Some(proof)) = (decision(kernel, ty), proof) else {
        return Ok(None);
    };
    let ctor = if holds { yes } else { no };
    let mut all = params;
    all.push(proof);
    Ok(Some(Value::new(ValueKind::ctor(ctor, all.into()))))
}

/// `.Yes(.Reflexivity)` of the decision `ty` whose proposition is an equality of two
/// equal literals: `.Reflexivity` is built only when its sides convert.
///
/// # Cost
///
/// One [`whnf`] and one [`refl_of`].
///
/// # Called by
///
/// [`crate::integers::operation`].
pub(crate) fn decide_same<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<Value>, Refusal> {
    let Some((params, yes, _)) = decision(kernel, ty) else {
        return Ok(None);
    };
    let Some(proposition) = params.first() else {
        return Ok(None);
    };
    let proposition = whnf(kernel, proposition)?;
    let Some(refl) = refl_of(kernel, &proposition)? else {
        return Ok(None);
    };
    let mut all = params;
    all.push(refl);
    Ok(Some(Value::new(ValueKind::ctor(yes, all.into()))))
}

/// The result `ty` of a checked sum: its parameters, then `.Ok`, the
/// constructor whose field is a pair, and `.Error`, the other.
///
/// # Cost
///
/// One [`two_answers`].
///
/// # Called by
///
/// [`hole_type`], [`crate::integers::checked`].
pub(crate) fn sum_or_not<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<(Vec<Value>, Answer, Answer)>, Refusal> {
    let Some((params, first, second)) = two_answers(kernel, ty)? else {
        return Ok(None);
    };
    let pair = |value: &Value| matches!(value.kind(), ValueKind::TupleTy(..));
    Ok(match (pair(&first.1), pair(&second.1)) {
        (true, false) => Some((params, first, second)),
        (false, true) => Some((params, second, first)),
        _ => None,
    })
}

// ---- for the strict evaluator -----------------------------------------------------

/// Runs `run` with a count of steps of its own, from zero, and puts the count
/// that was running back after it. The strict evaluator counts its steps
/// against its own limit and calls the rules of this module for single
/// steps, which would otherwise add up to one count across its whole run.
///
/// # Cost
///
/// Constant overhead around `run`; the cost is the closure's.
///
/// # Called by
///
/// `crate::strict::Machine::call_global`, `crate::strict::Machine::read_back`,
/// `crate::strict::Machine::resume`, `crate::strict::cells::Machine::record_at`.
pub(crate) fn apart<'a, T, S: Terms>(
    kernel: &mut Kernel<'a, S>,
    run: impl FnOnce(&mut Kernel<'a, S>) -> Result<T, Refusal>,
) -> Result<T, Refusal> {
    let (steps, busy) = (kernel.cache.steps, kernel.cache.busy);
    kernel.cache.busy = 0;
    begin(kernel);
    let done = run(kernel);
    kernel.cache.steps = steps;
    kernel.cache.busy = busy;
    done
}

/// A call of a builtin a literal rule computes, on arguments that read as
/// closed numbers or as literals, computed in binary, or `None` when the
/// global is none of those or an argument does not read so (`lang.md` 2.11).
///
/// # Cost
///
/// One [`compute`]: each argument is read by [`closed_number`] once, and the
/// arithmetic is on the bits of the numbers.
///
/// # Mirrors
///
/// `lus_core::eval::reduce_builtin`, the literal rules of the builtins,
/// `lang.md` 2.11.
///
/// # Called by
///
/// `crate::strict::Machine::call_global`, `crate::strict::Machine::resume`,
/// [`crate::floats::is_literal_call`].
pub(crate) fn literal_call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some(which) = builtin(kernel, id) else {
        return Ok(None);
    };
    compute(kernel, which, args)
}

/// True when a literal rule computes calls of this global: a function of
/// `Natural` that counts, `signed_difference`, `natural` or `integer`.
///
/// # Called by
///
/// `crate::strict::Machine::call_global`, `crate::strict::Machine::head`,
/// `crate::strict::Machine::global`, `crate::strict::Machine::replayable`.
pub(crate) fn is_literal_builtin<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    builtin(kernel, id).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::ids::Ix;
    use lus_term::integer::IntegerType;

    use crate::testing::Program;

    #[test]
    fn the_table_of_rules_agrees_with_the_scans_for_every_name_of_the_library() {
        use lus_term::library::Found;
        let mut program = Program::new();
        let builtins = program.signature.builtins_mut();
        // Every name of the library is a global of its own, and one more
        // global is named by none.
        let count = Known::ALL.len();
        for (at, known) in Known::ALL.iter().enumerate() {
            builtins.set(*known, Found::Global(GlobalId::new(at as u32)));
        }
        let kernel = program.kernel();
        let names = program.signature.builtins();
        for at in 0..=count {
            let id = GlobalId::new(at as u32);
            assert_eq!(machine(&kernel, id), machine_of(names, id), "{id:?}");
            assert_eq!(builtin(&kernel, id), builtin_of(names, id), "{id:?}");
            assert_eq!(reads_kept(&kernel, id), reads_of(names, id), "{id:?}");
            let layout = names.global(Known::PreludeLayoutOf) == Some(id)
                || names.global(Known::PreludeRepOf) == Some(id);
            assert_eq!(layout_primitive(&kernel, id), layout, "{id:?}");
        }
    }

    #[test]
    fn the_table_of_rules_names_what_the_library_names_and_nothing_else() {
        use lus_term::library::Found;
        let mut program = Program::new();
        let (add, length, rep, operation, other) = (
            GlobalId::new(5),
            GlobalId::new(6),
            GlobalId::new(7),
            GlobalId::new(8),
            GlobalId::new(9),
        );
        let builtins = program.signature.builtins_mut();
        builtins.set(Known::PreludeNaturalSum, Found::Global(add));
        builtins.set(Known::PreludeLength, Found::Global(length));
        builtins.set(Known::PreludeRepOf, Found::Global(rep));
        builtins.set(Known::OPERATIONS[0], Found::Global(operation));
        let kernel = program.kernel();
        assert_eq!(builtin(&kernel, add), Some(Builtin::Add));
        assert_eq!(reads_kept(&kernel, length), Some(Reads::Length));
        assert!(layout_primitive(&kernel, rep));
        assert_eq!(
            machine(&kernel, operation),
            Some(Machine::Operation(Operation::ALL[0]))
        );
        // Each answer is the scan's over the names of the library.
        let names = program.signature.builtins();
        for id in [add, length, rep, operation, other] {
            assert_eq!(machine(&kernel, id), machine_of(names, id));
            assert_eq!(builtin(&kernel, id), builtin_of(names, id));
            assert_eq!(reads_kept(&kernel, id), reads_of(names, id));
        }
        // A global the library names for no rule unfolds by its body alone.
        assert_eq!(machine(&kernel, other), None);
        assert_eq!(builtin(&kernel, other), None);
        assert_eq!(reads_kept(&kernel, other), None);
        assert!(!layout_primitive(&kernel, other));
    }

    #[test]
    fn a_literal_evaluates_to_itself_and_a_lost_term_is_malformed() {
        let mut program = Program::new();
        let term = program
            .store
            .add(Term::Integer(IntegerType::U64, 3), Origin(2));
        let lost = program.store.add(Term::Var(Ix(0)), Origin(4));
        let mut kernel = program.kernel();
        let value = eval(&mut kernel, &Env::new(), term).ok();
        assert!(matches!(
            value.as_ref().map(Value::kind),
            Some(ValueKind::Integer(IntegerType::U64, 3))
        ));
        let refused = eval(&mut kernel, &Env::new(), lost).err();
        assert_eq!(
            refused.as_ref().map(|refusal| refusal.why),
            Some(Why::Malformed)
        );
        // The refusal stands where the term was written.
        assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(4)));
    }

    #[test]
    fn a_substitution_keeps_what_mentions_none_of_its_variables() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let tuple = |fields: Vec<Value>| Value::new(ValueKind::Tuple(fields.into()));
        // `shared` mentions the variable 0 only, and stands twice.
        let shared = tuple(vec![Value::var(Lvl(0))]);
        let whole = tuple(vec![shared.clone(), Value::var(Lvl(1)), shared.clone()]);
        let map = BTreeMap::from([(Lvl(1), Value::new(ValueKind::Integer(IntegerType::U64, 7)))]);
        let Ok(made) = substitute(&mut kernel, &whole, &map) else {
            panic!("the substitution refused");
        };
        let ValueKind::Tuple(fields) = made.kind() else {
            panic!("a tuple stays a tuple");
        };
        // The variable is replaced, and what did not mention it is the
        // same value, not a copy.
        assert!(!made.same(&whole));
        assert!(matches!(
            fields.as_slice(),
            [first, middle, last]
                if first.same(&shared)
                    && last.same(&shared)
                    && matches!(middle.kind(), ValueKind::Integer(IntegerType::U64, 7))
        ));
        // A map that binds a variable the value does not mention changes
        // nothing.
        let other = BTreeMap::from([(Lvl(2), Value::new(ValueKind::Integer(IntegerType::U64, 7)))]);
        assert!(substitute(&mut kernel, &whole, &other).is_ok_and(|same| same.same(&whole)));
    }

    #[test]
    fn one_substitution_over_two_values_keeps_what_they_share() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let env = Env::new().push(Value::var(Lvl(0))).push(Value::var(Lvl(1)));
        let waiting = |env: &Env| {
            Value::new(ValueKind::Fix(
                lus_term::ids::FixId::new(0),
                env.clone(),
                Few::new(),
            ))
        };
        let (one, other) = (waiting(&env), waiting(&env));
        let map = BTreeMap::from([(Lvl(0), Value::new(ValueKind::Integer(IntegerType::U64, 7)))]);
        let mut under = Substituting::new(&map);
        let (Ok(one), Ok(other)) = (
            under.value(&mut kernel, &one),
            under.value(&mut kernel, &other),
        ) else {
            panic!("the substitution refused");
        };
        let (ValueKind::Fix(_, first, _), ValueKind::Fix(_, second, _)) =
            (one.kind(), other.kind())
        else {
            panic!("a function stays one");
        };
        // The environment the two shared is rewritten once.
        assert!(first.same(second));
        assert!(!first.same(&env));
        assert!(matches!(
            first.get(Ix(1)).map(Value::kind),
            Some(ValueKind::Integer(IntegerType::U64, 7))
        ));
    }

    #[test]
    fn placeholders_never_repeat() {
        let mut cache = Cache::new();
        let first = cache.placeholders(3);
        let next = cache.placeholders(1);
        assert_eq!(first, Lvl(FIRST_PLACEHOLDER));
        assert_eq!(next, Lvl(FIRST_PLACEHOLDER + 3));
        // The next global goes on from there: values made under this one
        // are still read.
        cache.clear();
        assert_eq!(cache.placeholders(1), Lvl(FIRST_PLACEHOLDER + 4));
    }

    #[test]
    fn placeholders_that_run_out_refuse_instead_of_repeating() {
        let program = Program::new();
        let mut kernel = program.kernel();
        // Two variables are left: `u32::MAX - 1` and `u32::MAX`.
        kernel.cache.placeholders = (1 << 31) - 2;
        let last = placeholders(&mut kernel, 2, Origin(1));
        assert_eq!(last, Ok(Lvl(u32::MAX - 1)));
        let refused = placeholders(&mut kernel, 1, Origin(1)).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
        // From there on every step refuses, whoever asked for the variables.
        let refused = whnf(
            &mut kernel,
            &Value::new(ValueKind::Integer(IntegerType::U64, 1)),
        )
        .err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }

    #[test]
    fn a_call_that_unfolds_to_itself_under_a_longer_spine_refuses() {
        use lus_core::testing::Builder;
        use lus_term::check::CheckInfo;
        use lus_term::signature::GlobalKind;
        use lus_term::term::{Unfold, Written};
        // `g = function (u: Natural) -> Natural { g(u).0 }`: each unfolding gives the
        // call back with one more projection waiting on it.
        let mut b = Builder::new();
        let sort = b.sort();
        let u = b.written(Written::None, "u", sort);
        let ty = b.pi(&[u], sort);
        let g = b.declare_global("g", ty, None, Unfold::Transparent, GlobalKind::Def);
        let head = b.global(g);
        let arg = b.var(0);
        let call = b.app(head, &[arg]);
        let body = b.proj(call, 0, "first");
        let body = b.lam(&[u], body);
        assert!(b.signature.set_global_body(g, body).is_ok());
        let info = CheckInfo::default();
        let mut kernel = Kernel::new(&b.store, &b.signature, &info);
        let called = Value::new(ValueKind::Global(
            g,
            few![Elim::App(few![Value::new(ValueKind::Integer(
                IntegerType::U64,
                1,
            ))])],
            None,
        ));
        let refused = whnf(&mut kernel, &called).err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }

    #[test]
    fn the_depth_limit_refuses_instead_of_overflowing() {
        let program = Program::new();
        let mut kernel = program.kernel();
        kernel.cache.depth = MAX_DEPTH;
        let refused = whnf(
            &mut kernel,
            &Value::new(ValueKind::Integer(IntegerType::U64, 1)),
        )
        .err();
        assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
    }
}
