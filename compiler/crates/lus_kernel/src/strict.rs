//! The strict evaluator of closed terms, which `constant` runs (`lang.md` 2.15).
//!
//! `eval` and `whnf` are lazy: an argument is kept as it was given, and a
//! loop of many turns builds a chain of calls that each turn forces again.
//! Here every argument that runs is a value before the call, and the
//! evaluator is a machine with its own stack of what is left to do: a call in
//! tail position replaces the term it runs, so a loop turns in place, and a
//! call that is not in tail position grows that stack, never the stack of the
//! kernel. A `Fix` is unrolled by iteration, not recursion.
//!
//! What is erased never runs: an argument, a field or a binding whose binder
//! is written `ghost` or whose type is of class `ghost` is evaluated lazily, as the
//! checker reads erased code, and it is not looked at again unless what runs
//! takes it apart. A value made lazily that what runs needs is run by the
//! machine itself, so a lazy rule never computes what the machine would
//! refuse to. A binding whose value may not end is not erased, whatever its
//! class: it runs where it is written, and the machine is stuck there
//! (`lang.md` 2.8).
//!
//! A `constant` inside the term is its value form: typing checks the two apart.
//!
//! The machine stops at a head that does not reduce, wherever what runs
//! needs it: a runtime variable, an external with no equation or a machine
//! extern on what is not a literal, a definition that may not end, an
//! `unbounded` loop, or a function that takes a cell (`lang.md` 2.8, 2.15).
//!
//! A call that is no term runs here, in the order of its block (`lang.md`
//! 2.15, rule 6 of 1.3): a binding whose value is one is never erased. The
//! machine has memory of its own for it (`memory`): the cell of a local with
//! an address, an array in it, the cells the allocators of `memory.lus` make
//! on the `Heap` of `checker_heap` (`heap`), `alloca`, and the reads and
//! writes of `memory.lus`, whole and at an index, through a cell or a place
//! inside one: the address of a field, of a cell `index` gives or of a range
//! `slice` gives. The cut of a record gives its tokens, and its mend puts
//! them back. An address and a token are symbols: variables of the kernel's
//! own, which no value form holds. A function that is tracked
//! emits no code, so a call of one gives tokens and runs nothing. A read or
//! a write at an address that is no cell of this memory is stuck at its
//! extern.
//!
//! One step is one reduction: a function called on its arguments, a global
//! unfolded, a `match` that takes a branch, a projection, a rule on literals.
//! A cell of an array read, written or built is a step too, so the steps
//! bound what the run holds (`lang.md` 2.15). The cell of a local made or
//! ended is a step too; a call of a tracked function runs nothing and is
//! none. At most `MAX_NESTING` evaluations wait on one another, and the
//! cells alive hold at most `memory::MAX_SLOTS` slots.
//!
//! The kernel adds no term to the store, so the result is not quoted to a
//! term: it is a value whose runtime part is a value form all the way down,
//! and `agrees` compares it with the value form the elaborator wrote.

use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_term::check::Kind;
use lus_term::ids::{Class, FixId, GlobalId, Ix, Lvl, MatchId, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Form, PiClass, Range, Term, Unfold, Written};
use num_bigint::BigUint;

use crate::class::{self, Class4};
use crate::eval::{self, apart};
use crate::memory::Memory;
use crate::typing::Context;
use crate::value::Few;
use crate::value::few;
use crate::value::{Closure, Elim, Env, FIRST_PLACEHOLDER, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

mod cells;
mod heap;

/// How many steps one strict evaluation may take (`lang.md` 2.15). A `constant`
/// cut short there is refused with `Why::Limit`: a limit of the compiler, not
/// of the language.
pub const MAX_STRICT_STEPS: u64 = 10_000_000;

/// How many evaluations may wait on one another, the outermost included: a
/// call that is not in tail position, an argument, a scrutinee. A call in
/// tail position waits on nothing, so a loop of any length stays at one. Past
/// it the evaluation is refused with `Why::Limit`.
pub const MAX_NESTING: u32 = 2_000;

/// The head that stopped a strict evaluation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuck {
    /// A variable with no value: a runtime variable of the context.
    Variable(Lvl),
    /// An extern with no equation, or a machine extern on what is not a
    /// literal, or a definition with no body.
    Extern(GlobalId),
    /// A definition that may not end, which never reduces (`lang.md` 2.8).
    MayNotEnd(GlobalId),
    /// An `unbounded` loop, which never reduces (`lang.md` 2.8).
    Unbounded(FixId),
    /// Something that is no value form and has no head of those kinds: a
    /// decided hole or a permission where a value that runs is asked for.
    Other,
}

/// What a strict evaluation ends with.
#[derive(Clone, Debug)]
pub enum Outcome {
    /// A value whose runtime part is a value form.
    Value(Value),
    /// The head that stopped it.
    Stuck(Stuck),
}

/// Evaluates `term`, of type `ty`, strictly in `cx`, within the limit of
/// `lang.md` 2.15. The variables of `cx` that have a value are read at it;
/// the others are stuck.
///
/// # Cost
///
/// One run of the machine, then one read of the result. The run takes one step
/// for each reduction, a call, an unfolding, a `match` branch, a projection or a
/// rule on literals, and a cell of an array read, written or built is a step
/// too, so the steps are bounded by [`MAX_STRICT_STEPS`] and the pending
/// evaluations by [`MAX_NESTING`], with [`Why::Limit`] past either. A global body
/// or declared type is evaluated once for the run and kept. Each call reads, for
/// every argument, the binders of the callee ([`crate::eval::binders`] clones the
/// whole list each time), so a call costs the square of its arity; and each
/// erased `let` walks every distinct term of its value to find what may not end,
/// each time the `let` is run, so a loop that runs one turns the walk once per
/// turn. The read of the result visits every part once, by the class of its type
/// ([`crate::class::class_of`] for each part).
///
/// # Mirrors
///
/// `lus_core::strict::evaluate`, the strict evaluation of a constant, `lang.md`
/// 2.15.
///
/// # Called by
///
/// [`normalize_within`], [`agrees`].
pub fn normalize<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    ty: &Value,
) -> Result<Outcome, Refusal> {
    normalize_within(kernel, cx, term, ty, MAX_STRICT_STEPS)
}

/// The same, within `limit` steps.
///
/// # Cost
///
/// As [`normalize`], with `limit` for [`MAX_STRICT_STEPS`].
///
/// # Mirrors
///
/// `lus_core::strict::evaluate`, the strict evaluation of a constant, `lang.md`
/// 2.15.
///
/// # Called by
///
/// [`normalize`].
pub fn normalize_within<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    ty: &Value,
    limit: u64,
) -> Result<Outcome, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    // The fields of an erased proof of one constructor are symbols in a
    // first run, so that the fuel of a turn keeps nothing of the turns
    // before it. A run that leaves one in its result, or stops, is run again
    // with each such proof reduced.
    match run_strict(kernel, cx, term, ty, limit, at, true)? {
        (outcome, false) => return Ok(outcome),
        (Outcome::Value(value), true) => discard([value]),
        (_, true) => {}
    }
    run_strict(kernel, cx, term, ty, limit, at, false).map(|(outcome, _)| outcome)
}

/// One strict run of [`normalize_within`], with the fields of an erased
/// proof of one constructor read apart from it or not, and whether the run
/// is to be made again without: it read them apart and left one in its
/// result, or stopped, or was refused.
fn run_strict<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    ty: &Value,
    limit: u64,
    at: Origin,
    apart_fields: bool,
) -> Result<(Outcome, bool), Refusal> {
    let mut machine = Machine {
        kernel,
        cx,
        frames: Vec::new(),
        globals: BTreeMap::new(),
        types: BTreeMap::new(),
        classes: BTreeMap::new(),
        tracked: BTreeMap::new(),
        tracked_values: BTreeMap::new(),
        given_tokens: BTreeMap::new(),
        memory: Memory::default(),
        places: BTreeMap::new(),
        views: Vec::new(),
        shells: BTreeMap::new(),
        steps: 0,
        limit,
        at,
        apart_fields,
        apart: BTreeSet::new(),
    };
    let ran = machine.run(Control::Eval(term, cx.env().clone()));
    let again = !machine.apart.is_empty();
    let value = match ran {
        Ok(Ok(value)) => value,
        Ok(Err(stuck)) => return Ok((Outcome::Stuck(stuck), again)),
        Err(_) if again => return Ok((Outcome::Stuck(Stuck::Other), true)),
        Err(refusal) => return Err(refusal),
    };
    match machine.read_back(&value, ty) {
        Ok(None) => {
            let again = again && holds_symbol(&value, &machine.apart);
            Ok((Outcome::Value(value), again))
        }
        Ok(Some(stuck)) => {
            discard([value]);
            Ok((Outcome::Stuck(stuck), again))
        }
        Err(_) if again => {
            discard([value]);
            Ok((Outcome::Stuck(Stuck::Other), true))
        }
        Err(refusal) => {
            discard([value]);
            Err(refusal)
        }
    }
}

/// True when a value holds one of `symbols` anywhere, in an erased part or
/// in what a function captured too.
fn holds_symbol(value: &Value, symbols: &BTreeSet<Lvl>) -> bool {
    let mut todo = vec![value.clone()];
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut envs: BTreeSet<usize> = BTreeSet::new();
    while let Some(value) = todo.pop() {
        if !seen.insert(value.address()) {
            continue;
        }
        if symbol(&value).is_some_and(|level| symbols.contains(&level)) {
            return true;
        }
        children_of(&value, &mut envs, &mut todo);
    }
    false
}

/// True when `term`, evaluated strictly, is the value form `form`: what a
/// `constant` computes is what the elaborator wrote in its place. What runs in
/// the two is compared part by part, with a list of its own, so a deep value
/// form costs no stack; a type, a function and an erased part are compared
/// by conversion.
///
/// # Cost
///
/// One [`normalize`], one [`crate::eval::eval`] of `form`, and one comparison
/// that visits each pair of parts once, with a [`crate::class::class_of`] of the
/// type of each pair and a [`crate::conv::conv`] for each type, function, erased
/// part or address. Both values are then dropped by [`discard`].
///
/// # Called by
///
/// `crate::typing::const_at`.
pub fn agrees<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    form: TermId,
    ty: &Value,
) -> Result<bool, Refusal> {
    let outcome = normalize(kernel, cx, term, ty)?;
    let Outcome::Value(value) = outcome else {
        return Ok(false);
    };
    let written = match eval::eval(kernel, cx.env(), form) {
        Ok(written) => written,
        Err(refusal) => {
            discard([value]);
            return Err(refusal);
        }
    };
    // A call of a function the checker runs is a value form that stands for
    // what it computes (`lang.md` 2.15): it is read as that.
    let written = match calls_a_checker_function(kernel, form) {
        true => match apart(kernel, |kernel| eval::whnf(kernel, &written)) {
            Ok(reduced) => reduced,
            Err(refusal) => {
                discard([value, written]);
                return Err(refusal);
            }
        },
        false => written,
    };
    let same = same_form(kernel, cx, &value, &written, ty);
    discard([value, written]);
    same
}

/// Whether a term is a call of a function the checker runs.
fn calls_a_checker_function<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> bool {
    let Some(Term::App(head, _)) = kernel.store.term(term) else {
        return false;
    };
    matches!(kernel.store.term(head), Some(Term::Global(global, ..)) if kernel.signature.runs_in_checker(global))
}

/// Drops values one node at a time, parents before children, so that a
/// value thousands of constructors deep costs no stack: when a node goes, the
/// nodes under it are still held by the list, and each goes in its own turn.
///
/// # Cost
///
/// Visits every distinct node once, with a set of addresses and a list of its
/// own: linear in the number of nodes, times the logarithm of that number for
/// the set.
///
/// # Called by
///
/// [`normalize_within`], [`agrees`], [`Machine::drop`].
pub fn discard(values: impl IntoIterator<Item = Value>) {
    let mut stack: Vec<(Value, bool)> = values.into_iter().map(|value| (value, false)).collect();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut envs: BTreeSet<usize> = BTreeSet::new();
    // Every node after the nodes under it.
    let mut order: Vec<Value> = Vec::new();
    while let Some((value, expanded)) = stack.pop() {
        if expanded {
            order.push(value);
            continue;
        }
        if !seen.insert(value.address()) {
            continue;
        }
        let mut children = Vec::new();
        children_of(&value, &mut envs, &mut children);
        stack.push((value, true));
        stack.extend(children.into_iter().map(|child| (child, false)));
    }
    while order.pop().is_some() {}
}

/// The values a value holds, the ones of environments not seen before
/// included.
fn children_of(value: &Value, envs: &mut BTreeSet<usize>, out: &mut Vec<Value>) {
    let spine = |spine: &[Elim], envs: &mut BTreeSet<usize>, out: &mut Vec<Value>| {
        for elim in spine {
            match elim {
                Elim::App(args) => out.extend(args.iter().cloned()),
                Elim::Proj(_) => {}
                Elim::Match(_, env) => env_values(env, envs, out),
            }
        }
    };
    let closure =
        |closure: &Closure, envs: &mut BTreeSet<usize>, out: &mut Vec<Value>| match closure {
            Closure::Term { env, .. } => env_values(env, envs, out),
            Closure::Value { value, .. } => out.push(value.clone()),
        };
    match value.kind() {
        ValueKind::Var(_, elims)
        | ValueKind::Global(_, elims, ..)
        | ValueKind::Decided(_, elims, _) => {
            spine(elims, envs, out);
        }
        ValueKind::Fix(_, env, elims) => {
            env_values(env, envs, out);
            spine(elims, envs, out);
        }
        ValueKind::Pi(telescope, body, _) | ValueKind::Lam(telescope, body) => {
            env_values(&telescope.env, envs, out);
            closure(body, envs, out);
        }
        ValueKind::TupleTy(telescope, _) => env_values(&telescope.env, envs, out),
        ValueKind::Tuple(values)
        | ValueKind::TypeCon(_, values, ..)
        | ValueKind::Ctor(_, values, ..) => {
            out.extend(values.iter().cloned());
        }
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => {}
        ValueKind::Array(..)
        | ValueKind::Frame(_)
        | ValueKind::FieldAt(..)
        | ValueKind::ArmAt(..)
        | ValueKind::ValueAt(..)
        | ValueKind::FrozenValue(..) => {
            out.extend(value.memory_parts());
        }
        ValueKind::Cast(cast) => {
            out.extend(value.memory_parts());
            spine(&cast.spine, envs, out);
        }
        ValueKind::Proof(proof) => {
            env_values(&proof.env, envs, out);
            spine(&proof.spine, envs, out);
        }
    }
}

/// The values of an environment down to the first cell seen before.
fn env_values(env: &Env, envs: &mut BTreeSet<usize>, out: &mut Vec<Value>) {
    let mut at = env.clone();
    while !at.is_empty() && envs.insert(at.address()) {
        let Some((values, rest)) = at.split() else {
            break;
        };
        out.extend(values.iter().rev().cloned());
        let rest = rest.clone();
        at = rest;
    }
}

/// The value of a call of the machine extern `id` on `arguments` whose equation
/// pairs a literal with `.Reflexivity` (`lang.md` 2.11): the literal, computed on
/// the literals alone, and the proof as the call's own second field. The
/// proof is erased, so the run takes it lazily as it takes any erased part,
/// and its equation is read only where something forces it. `None` where
/// the equation names no such pair, or its result type is no pair.
fn paired<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    which: eval::Machine,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some(first) = crate::integers::paired_literal(kernel, which, args)? else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let ValueKind::TupleTy(telescope, _) = result.kind() else {
        return Ok(None);
    };
    if eval::binder_count(kernel, telescope, Origin::CHECKER)? != 2 {
        return Ok(None);
    }
    let call = vec![Elim::App(args.to_vec().into()), Elim::Proj(1)];
    let proof = Value::new(ValueKind::Global(id, call.into(), None));
    Ok(Some(Value::new(ValueKind::Tuple(few![first, proof]))))
}

/// True when a value is runtime data: a literal, a constructor or a tuple.
fn is_data(value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Integer(..)
            | ValueKind::Nat(_)
            | ValueKind::Str(_)
            | ValueKind::Ctor(..)
            | ValueKind::Tuple(_)
    )
}

/// True when a value is a head with eliminations waiting on it: a call, a
/// projection or a `match` that did not reduce, which no value form is.
fn waits(value: &Value) -> bool {
    match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, ..)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine, _) => !spine.is_empty(),
        _ => false,
    }
}

/// The comparison of `agrees`: `computed`, a strict result, and `written`, a
/// value form, of type `ty`. The parts that run are compared by shape, and a
/// part the elaborator wrote that is not a value form is never equal to one.
fn same_form<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    computed: &Value,
    written: &Value,
    ty: &Value,
) -> Result<bool, Refusal> {
    let mut todo: Vec<(Value, Value, Value)> =
        vec![(computed.clone(), written.clone(), ty.clone())];
    // A pair compared once is not compared again: a value may share a part.
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
    while let Some((one, other, ty)) = todo.pop() {
        if !seen.insert((one.address(), other.address())) {
            continue;
        }
        let class = apart(kernel, |kernel| class::class_of(kernel, cx, &ty))?;
        if class == Class4::Zero {
            if !converts(kernel, cx, &one, &other)? {
                return Ok(false);
            }
            continue;
        }
        // The address of an element inside static memory is the call of
        // `at_cell` it is written as, which waits, and it is a value form
        // all the same (`lang.md` 2.15): two are one address by computation.
        let addresses = waits(&other)
            && crate::statics::is_address_value(kernel, &one)?
            && crate::statics::is_address_value(kernel, &other)?;
        // A float literal is the call of `from_bits` it is written as, or
        // the field `x` of it, and is a value form all the same (`lang.md`
        // 2.11): two are one float by computation.
        let floats = waits(&other)
            && crate::floats::is_literal(kernel, &one)?
            && crate::floats::is_literal(kernel, &other)?;
        // A vector constant is the calls of `splat` and `insert` it is
        // written as, and is a value form all the same (`lang.md` 2.15): two
        // are one vector when their keys, lanes and items are, whatever proof
        // each `inside` holds.
        let vector = match waits(&other) {
            true => apart(kernel, |kernel| crate::vectors::constant(kernel, &other))?,
            false => None,
        };
        let equal = match (one.kind(), other.kind()) {
            _ if addresses || floats => converts(kernel, cx, &one, &other)?,
            _ if vector.is_some() => {
                apart(kernel, |kernel| crate::vectors::constant(kernel, &one))? == vector
            }
            (ValueKind::Integer(s, a), ValueKind::Integer(t, b)) => s == t && a == b,
            (ValueKind::Nat(a), ValueKind::Nat(b)) => a == b,
            (ValueKind::Str(a), ValueKind::Str(b)) => a == b,
            (ValueKind::Ctor(c, xs, instance), ValueKind::Ctor(d, ys, ..)) => {
                if c != d || xs.len() != ys.len() {
                    return Ok(false);
                }
                let Some((params, count)) = eval::ctor_shape(kernel, *c) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                if xs.len() != params + count {
                    // A constructor given only some of its arguments is a
                    // function.
                    converts(kernel, cx, &one, &other)?
                } else {
                    let telescope = ctor_telescope(kernel, *c, instance)?;
                    let pairs = xs.iter().zip(ys).enumerate();
                    if !parts(kernel, cx, &telescope, xs, pairs, &mut todo)? {
                        return Ok(false);
                    }
                    true
                }
            }
            (ValueKind::Tuple(xs), ValueKind::Tuple(ys)) => {
                let shape = apart(kernel, |kernel| eval::whnf(kernel, &ty))?;
                let ValueKind::TupleTy(telescope, _) = shape.kind() else {
                    return Ok(false);
                };
                if xs.len() != ys.len() {
                    return Ok(false);
                }
                let pairs = xs.iter().zip(ys).enumerate();
                if !parts(kernel, cx, telescope, xs, pairs, &mut todo)? {
                    return Ok(false);
                }
                true
            }
            // A mention of a top-level definition that is not a function is
            // its value form (`lang.md` 2.2, 2.15). The run reads its body, so
            // what it computed is compared with the name by computation.
            (_, ValueKind::Global(_, spine, ..)) if spine.is_empty() => {
                converts(kernel, cx, &one, &other)?
            }
            _ if is_data(&one) || is_data(&other) || waits(&other) => false,
            // Two lambdas of one term are one function when what they
            // captured is one: the body is code, and a call in it that is no
            // term gives a new value at each run, so two runs of it are not
            // compared (`lang.md` 1.3, 2.15).
            (
                ValueKind::Lam(
                    left,
                    Closure::Term {
                        env: mine,
                        term: body,
                    },
                ),
                ValueKind::Lam(
                    right,
                    Closure::Term {
                        env: theirs,
                        term: other_body,
                    },
                ),
            ) if body == other_body && left.id == right.id && mine.len() == theirs.len() => {
                same_captures(kernel, cx, mine, theirs)?
            }
            // A function, a type, the name of a function or an extern value.
            _ => converts(kernel, cx, &one, &other)?,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The fields of two constructors or tuples of the telescope `telescope`:
/// an erased one is compared by conversion now, and one that runs is added
/// to `todo` with its type at the fields of `computed` before it.
fn parts<'v, S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    telescope: &Telescope,
    computed: &[Value],
    pairs: impl Iterator<Item = (usize, (&'v Value, &'v Value))>,
    todo: &mut Vec<(Value, Value, Value)>,
) -> Result<bool, Refusal> {
    let list = eval::binders(kernel, telescope, Origin::CHECKER)?;
    for (at, (one, other)) in pairs {
        let Some(binder) = list.get(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if binder.written == Written::Ghost {
            if !converts(kernel, cx, one, other)? {
                return Ok(false);
            }
            continue;
        }
        let before = computed.get(..at).unwrap_or(&[]);
        let ty = apart(kernel, |kernel| {
            eval::binder_type(kernel, telescope, binder, before)
        })?;
        todo.push((one.clone(), other.clone(), ty));
    }
    Ok(true)
}

/// Conversion, with a count of steps of its own.
/// Whether two environments of one lambda's term hold values that convert,
/// place by place.
///
/// # Cost
///
/// One [`converts`] per variable of the environments.
///
/// # Called by
///
/// [`same_form`].
fn same_captures<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    mine: &Env,
    theirs: &Env,
) -> Result<bool, Refusal> {
    for ix in 0..mine.len() {
        let (Some(one), Some(other)) = (mine.get(Ix(ix)), theirs.get(Ix(ix))) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (one, other) = (one.clone(), other.clone());
        if !converts(kernel, cx, &one, &other)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn converts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    one: &Value,
    other: &Value,
) -> Result<bool, Refusal> {
    apart(kernel, |kernel| {
        crate::conv::conv(kernel, cx.depth(), one, other)
    })
}

/// The telescope of a constructor's type: the parameters of its former, read
/// as erased, then its fields (`lang.md` 2.3).
fn ctor_telescope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ctor: lus_term::ids::CtorId,
    instance: &crate::value::Instance,
) -> Result<Telescope, Refusal> {
    let decl = kernel.signature.ctor(ctor);
    let owner = decl.and_then(|decl| kernel.signature.type_con(decl.type_con));
    let (Some(decl), Some(owner)) = (decl.copied(), owner.map(|owner| owner.own_params)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    // The parameters and the fields stand at the levels of the instance.
    let env = eval::former_env(kernel, decl.type_con, instance);
    Ok(Telescope {
        env,
        id: owner,
        rest: Some(decl.own_fields),
        implicit_first: true,
        made: None,
    })
}

/// What the machine does next.
enum Control {
    /// Evaluate this term in this environment.
    Eval(TermId, Env),
    /// Hand this value to the frame on top of the stack.
    Return(Value),
}

/// What is left to do with a value when it comes back.
enum Frame {
    /// The value is the head of a call; its arguments come next.
    Fun {
        args: Range<TermId>,
        env: Env,
        at: Origin,
    },
    /// The value is the next argument of a call that runs.
    Arg {
        fun: Value,
        done: Vec<Value>,
        args: Range<TermId>,
        env: Env,
        at: Origin,
    },
    /// The value is a function, to be called with these arguments.
    Apply { args: Vec<Value>, at: Origin },
    /// The value is the body of this global, a function kept for its next
    /// call and called now with these arguments.
    Unfold {
        id: GlobalId,
        args: Vec<Value>,
        at: Origin,
    },
    /// The value is bound, and the body runs under it.
    Let { body: TermId, env: Env },
    /// The value is the next field of a tuple of that type.
    Field {
        done: Vec<Value>,
        fields: Range<TermId>,
        env: Env,
        shape: Option<Telescope>,
    },
    /// The value is projected. `forced` once a lazy value was run for it.
    Proj {
        field: u32,
        at: Origin,
        forced: bool,
    },
    /// The value is taken apart. `forced` once a lazy value was run for it.
    Match {
        id: MatchId,
        env: Env,
        at: Origin,
        forced: bool,
    },
    /// The value is the body of this constant, kept for its next mention.
    Global(GlobalId),
    /// The value is the next element of `[a, b]`, of that element type.
    Item {
        elem: Value,
        done: Vec<Value>,
        items: Range<TermId>,
        env: Env,
    },
    /// The value is the element of `[e; n]`, of that element type and that
    /// count.
    Repeat {
        elem: Value,
        count: Value,
        at: Origin,
    },
}

impl Frame {
    /// The values the frame holds, the ones of its environment included.
    fn values(&self, envs: &mut BTreeSet<usize>, out: &mut Vec<Value>) {
        match self {
            Frame::Fun { env, .. } | Frame::Let { env, .. } => env_values(env, envs, out),
            Frame::Arg { fun, done, env, .. } => {
                out.push(fun.clone());
                out.extend(done.iter().cloned());
                env_values(env, envs, out);
            }
            Frame::Apply { args, .. } | Frame::Unfold { args, .. } => {
                out.extend(args.iter().cloned());
            }
            Frame::Field {
                done, env, shape, ..
            } => {
                out.extend(done.iter().cloned());
                env_values(env, envs, out);
                if let Some(shape) = shape {
                    env_values(&shape.env, envs, out);
                }
            }
            Frame::Match { env, .. } => env_values(env, envs, out),
            Frame::Item {
                elem, done, env, ..
            } => {
                out.push(elem.clone());
                out.extend(done.iter().cloned());
                env_values(env, envs, out);
            }
            Frame::Repeat { elem, count, .. } => {
                out.push(elem.clone());
                out.push(count.clone());
            }
            Frame::Proj { .. } | Frame::Global(_) => {}
        }
    }
}

/// One move: go on, or stop at a head.
enum Next {
    Go(Control),
    Stuck(Stuck),
}

struct Machine<'k, 'a, 'c, S: Terms> {
    kernel: &'k mut Kernel<'a, S>,
    /// The context the term stands in: the classes of its variables.
    cx: &'c Context,
    frames: Vec<Frame>,
    /// The value of each constant, and the body of each function, that the
    /// run unfolded, so that a table is computed once.
    globals: BTreeMap<GlobalId, Value>,
    /// The declared type of each global the run read, in weak head normal
    /// form.
    types: BTreeMap<GlobalId, Value>,
    /// Whether a type written as a global alone is of class `ghost`: the type of
    /// most binders, read once.
    classes: BTreeMap<TermId, bool>,
    /// Whether each global the run called is a tracked function.
    tracked: BTreeMap<GlobalId, bool>,
    /// The functions written in place that the run gave to a binder, a
    /// field or a binding of a tracked function type, by address, each with
    /// that type: a call of one gives the tokens of its type and runs
    /// nothing (`lang.md` 2.5). The value is kept, so its address is no
    /// other value's.
    tracked_values: BTreeMap<usize, (Value, Value)>,
    /// The tuples of tokens that calls of tracked functions gave, by
    /// address: a field of one is a token, taken at no step (`lang.md`
    /// 2.15). The value is kept, so its address is no other value's.
    given_tokens: BTreeMap<usize, Value>,
    /// The cells the run made.
    memory: Memory,
    /// The places inside a cell that `index` and `slice` gave, each by the
    /// symbol that stands for its address: the cell and the path to it.
    places: BTreeMap<Lvl, (Lvl, Vec<crate::memory::Step>)>,
    /// The two types of each view `retype` gave of a place, the type of the
    /// place and the one it is seen at, by the number its step holds.
    views: Vec<(Value, Value)>,
    /// The shell each cut of a record gave, by its symbol: the cell and
    /// the path of the record, and its type. The mend reads it.
    shells: BTreeMap<Lvl, (Lvl, Vec<crate::memory::Step>, Value)>,
    steps: u64,
    limit: u64,
    /// Where a refusal of the whole evaluation stands.
    at: Origin,
    /// Whether the fields of an erased proof of one constructor that has
    /// not reduced are symbols, without reducing it.
    apart_fields: bool,
    /// The symbols made so.
    apart: BTreeSet<Lvl>,
}

// The frames and the values kept may hold a long list the run built, which
// the default recursive `Drop` would take apart with one frame of stack for
// each node.
impl<S: Terms> Drop for Machine<'_, '_, '_, S> {
    fn drop(&mut self) {
        let mut envs = BTreeSet::new();
        let mut values = Vec::new();
        for frame in std::mem::take(&mut self.frames) {
            frame.values(&mut envs, &mut values);
        }
        values.extend(std::mem::take(&mut self.globals).into_values());
        for (value, ty) in std::mem::take(&mut self.tracked_values).into_values() {
            values.push(value);
            values.push(ty);
        }
        self.memory.values_into(&mut values);
        discard(values);
    }
}

impl<'k, 'a, 'c, S: Terms> Machine<'k, 'a, 'c, S> {
    /// Counts one reduction against the limit.
    fn tick(&mut self) -> Result<(), Refusal> {
        self.spend(1)
    }

    /// Counts `steps` reductions against the limit.
    fn spend(&mut self, steps: u64) -> Result<(), Refusal> {
        self.steps = self.steps.saturating_add(steps);
        if self.steps > self.limit {
            return Err(self.kernel.refuse(self.at, Why::Limit));
        }
        Ok(())
    }

    /// One more evaluation waiting, within `MAX_NESTING`.
    fn push(&mut self, frame: Frame) -> Result<(), Refusal> {
        if self.frames.len().saturating_add(1) >= MAX_NESTING as usize {
            return Err(self.kernel.refuse(self.at, Why::Limit));
        }
        self.frames.push(frame);
        Ok(())
    }

    fn place(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn malformed(&self, at: Origin) -> Refusal {
        self.kernel.refuse(at, Why::Malformed)
    }

    /// The value of `term` under `env` by the lazy rules: what is erased.
    fn lazy(&mut self, env: &Env, term: TermId) -> Result<Value, Refusal> {
        apart(self.kernel, |kernel| eval::eval(kernel, env, term))
    }

    /// Runs the machine until the stack is empty.
    fn run(&mut self, control: Control) -> Result<Result<Value, Stuck>, Refusal> {
        let mut control = control;
        loop {
            let next = match control {
                Control::Eval(term, env) => self.eval(term, env)?,
                Control::Return(value) => match self.frames.pop() {
                    None => return Ok(Ok(value)),
                    Some(frame) => self.resume(frame, value)?,
                },
            };
            control = match next {
                Next::Go(control) => control,
                Next::Stuck(stuck) => return Ok(Err(stuck)),
            };
        }
    }

    /// A variable bound to an array written out, as the program holds it.
    /// The context binds it as a type reads it, the list of its full cells
    /// (`lang.md` 2.10): `contents(T, items)` for `[a, b]` and `[.Initialized(e);
    /// n]` for `[e; n]`. What runs reads the values themselves: `items`, and
    /// `[e; n]`. `None` for any other value, which is read as it is. Only an
    /// erased value is a list of contents, and none is read where code runs.
    fn held(&self, value: &Value) -> Option<Value> {
        let builtins = *self.kernel.signature.builtins();
        let ValueKind::Global(id, spine, ..) = value.kind() else {
            return None;
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return None;
        };
        if builtins.global(Known::PreludeContents) == Some(*id) {
            let [_, items] = args.as_slice() else {
                return None;
            };
            return Some(items.clone());
        }
        if builtins.global(Known::PreludeReplicate) != Some(*id) {
            return None;
        }
        let [_, count, cell] = args.as_slice() else {
            return None;
        };
        let ValueKind::Ctor(made, fields, ..) = cell.kind() else {
            return None;
        };
        let [elem, item] = fields.as_slice() else {
            return None;
        };
        if builtins.ctor(Known::PreludeContentInitialized) != Some(*made) {
            return None;
        }
        let args = few![elem.clone(), count.clone(), item.clone()];
        Some(Value::new(ValueKind::Global(
            *id,
            few![Elim::App(args)],
            None,
        )))
    }

    /// Takes up a term.
    fn eval(&mut self, term: TermId, env: Env) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        let at = self.place(term);
        let Some(node) = store.term(term) else {
            return Err(self.malformed(at));
        };
        let control = match node {
            Term::Var(ix) => match env.get(ix) {
                Some(value) => {
                    let value = self.held(value).unwrap_or_else(|| value.clone());
                    return self.forced(value);
                }
                None => return Err(self.malformed(at)),
            },
            Term::Meta(_) | Term::MetaIn(..) => return Err(self.kernel.refuse(at, Why::Meta)),
            Term::App(fun, args) => {
                self.push(Frame::Fun {
                    args,
                    env: env.clone(),
                    at,
                })?;
                Control::Eval(fun, env)
            }
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.malformed(at));
                };
                let ty = self.lazy(&env, data.ty)?;
                // The cut of a record gives the pieces its binding names, and
                // so does the start of a constructor in an empty cell, once
                // the cell holds that constructor with every field empty.
                if let Some(Term::Form(form)) = store.term(data.value) {
                    let cut = match store.form(form) {
                        Some(Form::Cut(_)) => Some(self.cut_record(&ty, at)?),
                        Some(Form::Begin(_, _, ctor)) => Some(self.begin_record(&ty, ctor, at)?),
                        _ => None,
                    };
                    if let Some(cut) = cut {
                        return match cut {
                            Some(pieces) => {
                                Ok(Next::Go(Control::Eval(data.body, env.push(pieces))))
                            }
                            None => Ok(Next::Stuck(Stuck::Other)),
                        };
                    }
                }
                // A call that is no term runs where it is written, whatever
                // it gives (`lang.md` 2.15): an action, and a loop that is
                // one.
                if !self.acts(data.value)
                    && !self.loop_acts(data.value, &env)?
                    && self.erased(data.written, data.ty, &ty)?
                {
                    // A binding whose value may not end runs where it is
                    // written whatever its class, so it is not erased, and
                    // what reaches it is stuck there (`lang.md` 2.8).
                    if let Some(stuck) = self.never_ends(data.value) {
                        return Ok(Next::Stuck(stuck));
                    }
                    let value = self.lazy(&env, data.value)?;
                    self.note_tracked(&value, &ty)?;
                    Control::Eval(data.body, env.push(value))
                } else {
                    self.push(Frame::Let {
                        body: data.body,
                        env: env.clone(),
                    })?;
                    Control::Eval(data.value, env)
                }
            }
            Term::Tuple(ty, fields) => {
                let ty = self.lazy(&env, ty)?;
                let ty = apart(self.kernel, |kernel| eval::whnf(kernel, &ty))?;
                let shape = match ty.kind() {
                    ValueKind::TupleTy(telescope, _) => Some(telescope.clone()),
                    _ => None,
                };
                return self.next_field(Vec::new(), fields, env, shape);
            }
            Term::Proj(base, field, _) => {
                self.push(Frame::Proj {
                    field,
                    at,
                    forced: false,
                })?;
                Control::Eval(base, env)
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return Err(self.malformed(at));
                };
                self.push(Frame::Match {
                    id,
                    env: env.clone(),
                    at,
                    forced: false,
                })?;
                // A `match` on an address takes apart the value its access
                // says the cell holds: erased, and read lazily, as the tag
                // the cell holds is that value's (`lang.md` 2.6).
                match data.place {
                    Some(_) => Control::Return(self.lazy(&env, data.scrutinee)?),
                    None => Control::Eval(data.scrutinee, env),
                }
            }
            Term::Global(id, ..) => return self.global(id),
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(self.malformed(at));
                };
                let itself = Value::new(ValueKind::Fix(id, env.clone(), Few::new()));
                // A loop with no state is its result where it is written
                // (`lang.md` 2.14): it runs now.
                if !eval::is_stateless_loop(self.kernel, id) {
                    Control::Return(itself)
                } else if data.unfold == Unfold::Transparent {
                    self.tick()?;
                    Control::Eval(data.body, env.push(itself))
                } else {
                    return Ok(Next::Stuck(Stuck::Unbounded(id)));
                }
            }
            // A `constant` is its value form, which typing checked against its
            // term (`lang.md` 2.15).
            Term::Const(_, form) => Control::Eval(form, env),
            // A `cast` is its value where the program runs: nothing of it
            // computes (`lang.md` 1.5).
            Term::Cast(range) => match eval::cast_parts(store, range) {
                Some(parts) => Control::Eval(parts.value, env),
                None => return Err(self.malformed(at)),
            },
            Term::List(elem, items) => {
                let elem = self.lazy(&env, elem)?;
                return self.next_item(elem, Vec::new(), items, env);
            }
            Term::Repeat(elem, item, count) => {
                let elem = self.lazy(&env, elem)?;
                let count = self.lazy(&env, count)?;
                self.push(Frame::Repeat { elem, count, at })?;
                Control::Eval(item, env)
            }
            Term::Form(id) => match store.form(id) {
                Some(Form::Cell(_)) => return self.cell(at),
                Some(Form::End(frame, _)) => return self.end(frame, &env, at),
                Some(Form::Mend(_, parts)) => return self.mend_record(parts, &env, at),
                // A cut and a start stand where a binding names their pieces.
                Some(Form::Cut(_) | Form::Begin(..)) => return Ok(Next::Stuck(Stuck::Other)),
                Some(_) => Control::Return(self.lazy(&env, term)?),
                None => return Err(self.malformed(at)),
            },
            // The rest computes nothing: a type, a function, a literal, a
            // constructor with no argument yet, a hole, a permission.
            _ => Control::Return(self.lazy(&env, term)?),
        };
        Ok(Next::Go(control))
    }

    /// A value read from an environment: a lazy value that the machine can
    /// run is run, so that what runs never holds one.
    fn forced(&mut self, value: Value) -> Result<Next, Refusal> {
        if self.replayable(&value)? {
            return self.replay(&value);
        }
        Ok(Next::Go(Control::Return(value)))
    }

    /// True when `value` is a lazy value whose head the machine reduces: a
    /// call of a global that reduces, a constant that has a body, or a local
    /// function or a running loop with eliminations waiting on it.
    fn replayable(&mut self, value: &Value) -> Result<bool, Refusal> {
        Ok(match value.kind() {
            ValueKind::Global(id, spine, ..) => {
                let kernel = &*self.kernel;
                let builtin =
                    eval::machine(kernel, *id).is_some() || eval::is_literal_builtin(kernel, *id);
                if spine.is_empty() {
                    !builtin && self.body(*id).is_some() && !self.is_function(*id)?
                } else {
                    builtin || self.body(*id).is_some()
                }
            }
            ValueKind::Fix(id, _, spine) => {
                !spine.is_empty()
                    && self
                        .kernel
                        .store
                        .fix_data(*id)
                        .is_some_and(|data| data.unfold == Unfold::Transparent)
            }
            _ => false,
        })
    }

    /// Runs a value `replayable` said yes to: its head, and then each
    /// elimination waiting on it, by the machine.
    fn replay(&mut self, value: &Value) -> Result<Next, Refusal> {
        let at = self.at;
        let spine = match value.kind() {
            ValueKind::Global(_, spine, ..) | ValueKind::Fix(_, _, spine) => spine,
            _ => return Ok(Next::Go(Control::Return(value.clone()))),
        };
        for elim in spine.iter().rev() {
            let frame = match elim {
                Elim::App(args) => Frame::Apply {
                    args: args.to_vec(),
                    at,
                },
                Elim::Proj(field) => Frame::Proj {
                    field: *field,
                    at,
                    forced: false,
                },
                Elim::Match(id, env) => Frame::Match {
                    id: *id,
                    env: env.clone(),
                    at,
                    forced: false,
                },
            };
            self.push(frame)?;
        }
        match value.kind() {
            ValueKind::Global(id, ..) => self.global(*id),
            ValueKind::Fix(id, env, _) => {
                let itself = Value::new(ValueKind::Fix(*id, env.clone(), Few::new()));
                match self.kernel.store.fix_data(*id) {
                    Some(data) if eval::is_stateless_loop(self.kernel, *id) => {
                        self.tick()?;
                        Ok(Next::Go(Control::Eval(data.body, env.push(itself))))
                    }
                    Some(_) => Ok(Next::Go(Control::Return(itself))),
                    None => Err(self.malformed(at)),
                }
            }
            _ => Ok(Next::Go(Control::Return(value.clone()))),
        }
    }

    /// A global mentioned. A function, a builtin a rule computes included,
    /// stands for itself until it is called. A constant is the value of its
    /// body, from the ones kept when it was unfolded before; one that may not
    /// end stops the run there, and one with no body is itself.
    fn global(&mut self, id: GlobalId) -> Result<Next, Refusal> {
        let kernel = &*self.kernel;
        if eval::is_literal_builtin(kernel, id)
            || eval::machine(kernel, id).is_some()
            || self.is_function(id)?
        {
            return Ok(Next::Go(Control::Return(bare(id))));
        }
        if self.may_not_end(id) {
            return Ok(Next::Stuck(Stuck::MayNotEnd(id)));
        }
        let Some(body) = self.body(id) else {
            return Ok(Next::Go(Control::Return(bare(id))));
        };
        self.tick()?;
        if let Some(value) = self.globals.get(&id) {
            return Ok(Next::Go(Control::Return(value.clone())));
        }
        self.push(Frame::Global(id))?;
        let env = eval::standing_env(self.kernel, id);
        Ok(Next::Go(Control::Eval(body, env)))
    }

    /// The body of a global that runs here: a transparent definition with a
    /// body that may end (`lang.md` 2.8, 2.15). One whose call is no term
    /// runs as any other does (rule 6 of 1.3).
    fn body(&self, id: GlobalId) -> Option<TermId> {
        let decl = self.kernel.signature.global(id)?;
        let reduces = decl.kind == GlobalKind::Def
            && decl.unfold == Unfold::Transparent
            && !self.may_not_end(id);
        if reduces { decl.body() } else { None }
    }

    /// True when the global is a definition that may not end: the table says
    /// so, or it is opaque (`lang.md` 2.8).
    fn may_not_end(&self, id: GlobalId) -> bool {
        let table = crate::listed_endless(self.kernel.info, id);
        table
            || self
                .kernel
                .signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.unfold == Unfold::Opaque)
    }

    /// The first head in `term` that may not end, in the order its parts are
    /// written: a mention of a definition that may not end, or an
    /// `unbounded` loop (`lang.md` 2.8: a mention is enough). `None` when
    /// the term has none. A term the store does not hold stops at no head of
    /// its own.
    fn never_ends(&self, term: TermId) -> Option<Stuck> {
        let store = self.kernel.store;
        let mut todo = vec![term];
        let mut seen = BTreeSet::new();
        let mut parts = Vec::new();
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            let Some(node) = store.term(at) else {
                return Some(Stuck::Other);
            };
            match node {
                Term::Global(id, ..) if self.may_not_end(id) => return Some(Stuck::MayNotEnd(id)),
                Term::Fix(id)
                    if store.fix_data(id).map(|data| data.unfold) != Some(Unfold::Transparent) =>
                {
                    return Some(Stuck::Unbounded(id));
                }
                _ => {}
            }
            if crate::ending::parts_into(store, self.kernel.signature, node, &mut parts).is_none() {
                return Some(Stuck::Other);
            }
            // The first part written is taken up first.
            todo.extend(parts.iter().rev().map(|part| part.term));
        }
        None
    }

    /// The declared type of a global, in weak head normal form.
    fn global_type(&mut self, id: GlobalId) -> Result<Value, Refusal> {
        if let Some(ty) = self.types.get(&id) {
            return Ok(ty.clone());
        }
        let Some(decl) = self.kernel.signature.global(id) else {
            return Err(self.malformed(self.at));
        };
        let term = decl.ty;
        let ty = apart(self.kernel, |kernel| {
            let env = eval::standing_env(kernel, id);
            let ty = eval::eval(kernel, &env, term)?;
            eval::whnf(kernel, &ty)
        })?;
        self.types.insert(id, ty.clone());
        Ok(ty)
    }

    /// True when the global is of a function type: its name is a value form.
    fn is_function(&mut self, id: GlobalId) -> Result<bool, Refusal> {
        Ok(matches!(self.global_type(id)?.kind(), ValueKind::Pi(..)))
    }

    /// True when a binder written `written` with the type `ty`, written as the
    /// term `term`, is erased: written `ghost`, or of a type of class `ghost`
    /// (`lang.md` 1.1).
    fn erased(&mut self, written: Written, term: TermId, ty: &Value) -> Result<bool, Refusal> {
        if let Some(erased) = self.known_erased(written, term) {
            return Ok(erased);
        }
        let alone = matches!(self.kernel.store.term(term), Some(Term::Global(..)));
        let cx = self.cx;
        let class = apart(self.kernel, |kernel| class::class_of(kernel, cx, ty))?;
        let erased = class == Class4::Zero;
        if alone {
            self.classes.insert(term, erased);
        }
        Ok(erased)
    }

    /// Whether a binder written `written`, of the type written as the term
    /// `term`, is erased, when that is known before its type is evaluated:
    /// it is written `ghost`, or its type is a global alone, which reads the
    /// same everywhere, and was read before.
    fn known_erased(&self, written: Written, term: TermId) -> Option<bool> {
        if written == Written::Ghost {
            return Some(true);
        }
        match self.kernel.store.term(term) {
            Some(Term::Global(..)) => self.classes.get(&term).copied(),
            _ => None,
        }
    }

    /// True when the binder at `at` of `telescope`, after the values
    /// `earlier`, is erased.
    fn erased_binder(
        &mut self,
        telescope: &Telescope,
        at: usize,
        earlier: &[Value],
    ) -> Result<bool, Refusal> {
        let list = eval::binders(self.kernel, telescope, self.at)?;
        let Some(binder) = list.get(at) else {
            return Ok(false);
        };
        if let Some(erased) = self.known_erased(binder.written, binder.ty) {
            return Ok(erased);
        }
        let before = earlier.get(..at).unwrap_or(earlier);
        let ty = apart(self.kernel, |kernel| {
            eval::binder_type(kernel, telescope, binder, before)
        })?;
        self.erased(binder.written, binder.ty, &ty)
    }

    /// True when the next argument of a call of `fun`, after `done`, is given
    /// to an erased binder: a parameter of a constructor's type, an argument
    /// of a type former, or a binder written `ghost` or of a type of class `ghost`.
    fn erased_arg(&mut self, fun: &Value, done: &[Value]) -> Result<bool, Refusal> {
        if matches!(fun.kind(), ValueKind::TypeCon(..)) {
            return Ok(true);
        }
        match self.binder_of(fun, done)? {
            Some((telescope, at, earlier)) => self.erased_binder(&telescope, at, &earlier),
            None => Ok(false),
        }
    }

    /// The telescope the next argument of a call of `fun`, after `done`, is
    /// given to, with the place of its binder there and the values before
    /// it. `None` for a callee that has no binder of its own to read.
    fn binder_of(
        &mut self,
        fun: &Value,
        done: &[Value],
    ) -> Result<Option<(Telescope, usize, Vec<Value>)>, Refusal> {
        let at = done.len();
        Ok(match fun.kind() {
            ValueKind::Lam(telescope, _) => Some((telescope.clone(), at, done.to_vec())),
            ValueKind::Fix(id, env, spine) if spine.is_empty() => {
                let Some(data) = self.kernel.store.fix_data(*id) else {
                    return Err(self.malformed(self.at));
                };
                let telescope = Telescope::of_term(env.clone(), data.telescope);
                Some((telescope, at, done.to_vec()))
            }
            ValueKind::Global(id, spine, ..) if spine.is_empty() => {
                match self.global_type(*id)?.kind() {
                    ValueKind::Pi(telescope, _, _) => Some((telescope.clone(), at, done.to_vec())),
                    _ => None,
                }
            }
            ValueKind::Ctor(ctor, taken, instance) => {
                let telescope = ctor_telescope(self.kernel, *ctor, instance)?;
                let mut earlier = taken.to_vec();
                earlier.extend(done.iter().cloned());
                Some((telescope, taken.len().saturating_add(at), earlier))
            }
            _ => None,
        })
    }

    /// Notes `value`, given as the next argument of a call of `fun` after
    /// `done`, as a tracked function when its binder is of a tracked
    /// function type.
    fn note_arg(&mut self, fun: &Value, done: &[Value], value: &Value) -> Result<(), Refusal> {
        if !written_function(value) {
            return Ok(());
        }
        if let Some((telescope, at, earlier)) = self.binder_of(fun, done)? {
            let list = eval::binders(self.kernel, &telescope, self.at)?;
            if let Some(binder) = list.get(at) {
                let before = earlier.get(..at).unwrap_or(&earlier);
                let ty = apart(self.kernel, |kernel| {
                    eval::binder_type(kernel, &telescope, binder, before)
                })?;
                self.note_tracked(value, &ty)?;
            }
        }
        Ok(())
    }

    /// Notes `value` as a tracked function when it is a function written in
    /// place and `ty` is a tracked function type (`lang.md` 2.5): a function
    /// is of the kind of the type it is given as.
    fn note_tracked(&mut self, value: &Value, ty: &Value) -> Result<(), Refusal> {
        if !written_function(value) {
            return Ok(());
        }
        let ty = apart(self.kernel, |kernel| eval::whnf(kernel, ty))?;
        if matches!(ty.kind(), ValueKind::Pi(_, _, PiClass::Tracked)) {
            self.tracked_values
                .insert(value.address(), (value.clone(), ty));
        }
        Ok(())
    }

    /// The next argument of a call of `fun`, after `done`: an erased one is
    /// taken lazily, and the first that runs is evaluated. With none left,
    /// the call.
    fn next_arg(
        &mut self,
        fun: Value,
        mut done: Vec<Value>,
        args: Range<TermId>,
        env: Env,
        at: Origin,
    ) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        loop {
            let Some(&term) = store.terms(args).get(done.len()) else {
                return self.apply(fun, done, at);
            };
            if self.erased_arg(&fun, &done)? {
                let value = self.lazy(&env, term)?;
                self.note_arg(&fun, &done, &value)?;
                done.push(value);
                continue;
            }
            self.push(Frame::Arg {
                fun,
                done,
                args,
                env: env.clone(),
                at,
            })?;
            return Ok(Next::Go(Control::Eval(term, env)));
        }
    }

    /// The next field of a tuple, after `done`, as `next_arg` takes the next
    /// argument. With none left, the tuple.
    fn next_field(
        &mut self,
        mut done: Vec<Value>,
        fields: Range<TermId>,
        env: Env,
        shape: Option<Telescope>,
    ) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        loop {
            let at = done.len();
            let Some(&term) = store.terms(fields).get(at) else {
                return Ok(Next::Go(Control::Return(Value::new(ValueKind::Tuple(
                    done.into(),
                )))));
            };
            let erased = match &shape {
                Some(telescope) => self.erased_binder(telescope, at, &done)?,
                None => false,
            };
            if erased {
                let value = self.lazy(&env, term)?;
                if let Some(telescope) = &shape {
                    let list = eval::binders(self.kernel, telescope, self.at)?;
                    if let Some(binder) = list.get(at) {
                        let ty = apart(self.kernel, |kernel| {
                            eval::binder_type(kernel, telescope, binder, &done)
                        })?;
                        self.note_tracked(&value, &ty)?;
                    }
                }
                done.push(value);
                continue;
            }
            self.push(Frame::Field {
                done,
                fields,
                env: env.clone(),
                shape,
            })?;
            return Ok(Next::Go(Control::Eval(term, env)));
        }
    }

    /// Hands a value to a frame.
    fn resume(&mut self, frame: Frame, value: Value) -> Result<Next, Refusal> {
        let control = match frame {
            Frame::Fun { args, env, at } => return self.next_arg(value, Vec::new(), args, env, at),
            Frame::Arg {
                fun,
                mut done,
                args,
                env,
                at,
            } => {
                self.note_arg(&fun, &done, &value)?;
                done.push(value);
                return self.next_arg(fun, done, args, env, at);
            }
            Frame::Apply { args, at } => return self.apply(value, args, at),
            Frame::Unfold { id, args, at } => {
                self.globals.insert(id, value.clone());
                return self.apply(value, args, at);
            }
            Frame::Let { body, env } => Control::Eval(body, env.push(value)),
            Frame::Field {
                mut done,
                fields,
                env,
                shape,
            } => {
                done.push(value);
                return self.next_field(done, fields, env, shape);
            }
            Frame::Proj { field, at, forced } => {
                if !forced && self.replayable(&value)? {
                    self.push(Frame::Proj {
                        field,
                        at,
                        forced: true,
                    })?;
                    return self.replay(&value);
                }
                let full = match value.kind() {
                    ValueKind::Tuple(_) => true,
                    ValueKind::Ctor(ctor, args, ..) => eval::ctor_shape(self.kernel, *ctor)
                        .is_some_and(|(params, fields)| args.len() == params + fields),
                    _ => false,
                };
                // The field `x` of a float literal call is the float literal
                // (`lang.md` 2.11), and the field of a call of `splat` or
                // `insert` of value form is a vector constant (`lang.md`
                // 2.15).
                let literal = !full
                    && apart(self.kernel, |kernel| {
                        Ok(crate::floats::is_literal_call(kernel, &value)?
                            || crate::vectors::is_value_call(kernel, &value)?)
                    })?;
                if !full && !literal && symbol(&value).is_none() {
                    return Ok(Next::Stuck(self.head(&value)));
                }
                if literal {
                    self.tick()?;
                }
                // A field of a token, or of what a tracked function gave, is
                // a token, and no step (`lang.md` 2.15).
                if full && !self.given_tokens.contains_key(&value.address()) {
                    self.tick()?;
                }
                Control::Return(apart(self.kernel, |kernel| {
                    eval::project(kernel, &value, field, at)
                })?)
            }
            Frame::Match {
                id,
                env,
                at,
                forced,
            } => {
                if !forced && self.replayable(&value)? {
                    self.push(Frame::Match {
                        id,
                        env,
                        at,
                        forced: true,
                    })?;
                    return self.replay(&value);
                }
                return self.take_apart(id, env, value, at);
            }
            Frame::Global(id) => {
                self.globals.insert(id, value.clone());
                Control::Return(value)
            }
            Frame::Item {
                elem,
                mut done,
                items,
                env,
            } => {
                done.push(value);
                return self.next_item(elem, done, items, env);
            }
            Frame::Repeat { elem, count, at } => {
                let count = apart(self.kernel, |kernel| eval::whnf(kernel, &count))?;
                let ValueKind::Nat(count) = count.kind() else {
                    return Ok(Next::Stuck(self.head(&count)));
                };
                // A count no word holds is past every limit.
                let Ok(count) = u64::try_from(count) else {
                    return Err(self.kernel.refuse(at, Why::Limit));
                };
                self.spend(count)?;
                let mut list = self.nil(&elem, at)?;
                for _ in 0..count {
                    list = self.cons(&elem, value.clone(), list, at)?;
                }
                Control::Return(list)
            }
        };
        Ok(Next::Go(control))
    }

    /// `fun` called with `arguments`, every one that runs a value already. A
    /// function substitutes and runs its body in the place of the call, so a
    /// call in tail position takes no room on the stack.
    fn apply(&mut self, fun: Value, args: Vec<Value>, at: Origin) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        // A tracked function emits no code, a local one as a declared one:
        // what a call of it gives is tokens (`lang.md` 2.5, 2.15).
        if let Some(ty) = self.tracked_type(&fun, at)? {
            self.tick()?;
            let tokens = self.tokens(&ty, &args, at)?;
            return Ok(Next::Go(Control::Return(tokens)));
        }
        match fun.kind() {
            ValueKind::Lam(telescope, Closure::Term { env, term }) => {
                let count = eval::binder_count(self.kernel, telescope, at)?;
                if count != args.len() {
                    return Err(self.kernel.refuse(at, Why::Arity));
                }
                self.tick()?;
                Ok(Next::Go(Control::Eval(*term, env.extend(&args))))
            }
            ValueKind::Fix(id, env, spine) if spine.is_empty() => {
                let Some(data) = store.fix_data(*id) else {
                    return Err(self.malformed(at));
                };
                if data.unfold != Unfold::Transparent {
                    return Ok(Next::Stuck(Stuck::Unbounded(*id)));
                }
                let stateless = eval::is_stateless_loop(self.kernel, *id);
                let wanted = store.telescope_len(data.telescope) as usize;
                if args.len() != wanted {
                    return Err(self.kernel.refuse(at, Why::Arity));
                }
                let inner = if stateless {
                    env.push(fun.clone())
                } else {
                    env.extend(&args).push(fun.clone())
                };
                self.tick()?;
                Ok(Next::Go(Control::Eval(data.body, inner)))
            }
            ValueKind::Global(id, spine, ..) if spine.is_empty() => {
                self.call_global(*id, fun.clone(), args, at)
            }
            // A constructor or a type former takes its arguments; a proof
            // applied is a proof.
            ValueKind::Ctor(..)
            | ValueKind::TypeCon(..)
            | ValueKind::Decided(..)
            | ValueKind::Lam(_, Closure::Value { .. }) => {
                let value = apart(self.kernel, |kernel| eval::apply(kernel, &fun, args, at))?;
                Ok(Next::Go(Control::Return(value)))
            }
            _ => Ok(Next::Stuck(self.head(&fun))),
        }
    }

    /// A call of a global: a rule of `lang.md` 2.11 or 2.15 when one fires,
    /// the body when there is one that may be run, and stuck otherwise.
    fn call_global(
        &mut self,
        id: GlobalId,
        fun: Value,
        args: Vec<Value>,
        at: Origin,
    ) -> Result<Next, Refusal> {
        if let Some(next) = self.byte_call(id, &args, at)? {
            return Ok(next);
        }
        if let Some(next) = self.memory_call(id, &args, at)? {
            return Ok(next);
        }
        if let Some(next) = self.heap_call(id, &args, at)? {
            return Ok(next);
        }
        if let Some(next) = self.place_call(id, &args, at)? {
            return Ok(next);
        }
        // `checker_heap` gives the `Heap` of the checker's memory, a token
        // of its own, and `close_checker_heap` takes it back and gives the
        // one value of `Unit` (`lang.md` 2.15).
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        if Some(id) == builtins.global(Known::MemoryCheckerHeap) && args.is_empty() {
            self.tick()?;
            let heap = eval::new_value(self.kernel, at)?;
            return Ok(Next::Go(Control::Return(heap)));
        }
        if Some(id) == builtins.global(Known::MemoryCloseCheckerHeap) && args.len() == 1 {
            let signature = self.kernel.signature;
            let only = builtins
                .type_con(Known::PreludeUnit)
                .and_then(|unit| signature.type_con(unit));
            let Some(&[unit]) = only.map(|decl| decl.ctors.as_slice()) else {
                return Err(self.malformed(at));
            };
            self.tick()?;
            let unit = Value::new(ValueKind::ctor(unit, Few::new()));
            return Ok(Next::Go(Control::Return(unit)));
        }
        // `from_bits` of an integer literal is a float literal: the call is
        // its own value (`lang.md` 2.11).
        if Some(id) == builtins.global(Known::FloatsFromBits) {
            let call = Value::new(ValueKind::Global(
                id,
                few![Elim::App(args.iter().cloned().collect())],
                None,
            ));
            if apart(self.kernel, |kernel| {
                crate::floats::is_literal_call(kernel, &call)
            })? {
                self.tick()?;
                return Ok(Next::Go(Control::Return(call)));
            }
        }
        // `splat` and `insert` on closed operands of value form give a vector
        // constant: the call is its own value, and one step (`lang.md`
        // 2.15). On any other operands each is an external with no equation.
        if Some(id) == builtins.global(Known::SimdSplat)
            || Some(id) == builtins.global(Known::SimdInsert)
        {
            let call = Value::new(ValueKind::Global(
                id,
                few![Elim::App(args.iter().cloned().collect())],
                None,
            ));
            if apart(self.kernel, |kernel| {
                crate::vectors::is_value_call(kernel, &call)
            })? {
                self.tick()?;
                return Ok(Next::Go(Control::Return(call)));
            }
        }
        let kernel = &*self.kernel;
        if let Some(which) = eval::machine(kernel, id) {
            let computed = apart(self.kernel, |kernel| {
                match paired(kernel, which, id, &args)? {
                    Some(pair) => Ok(Some(pair)),
                    None => eval::equation(kernel, which, id, &args),
                }
            })?;
            return match computed {
                Some(value) => {
                    self.tick()?;
                    Ok(Next::Go(Control::Return(value)))
                }
                None => Ok(Next::Stuck(self.waiting(id, args))),
            };
        }
        if eval::is_literal_builtin(kernel, id) {
            let computed = apart(self.kernel, |kernel| eval::literal_call(kernel, id, &args))?;
            if let Some(value) = computed {
                self.tick()?;
                return Ok(Next::Go(Control::Return(value)));
            }
            // Not closed numbers: the builtin runs through its body, as
            // `whnf` runs it.
        }
        let ty = self.global_type(id)?;
        if self.is_tracked(id, &ty)? {
            // A tracked function emits no code: what it gives is tokens, and
            // it runs nothing, so it is no step.
            let tokens = self.tokens(&ty, &args, at)?;
            return Ok(Next::Go(Control::Return(tokens)));
        }
        let cx = self.cx;
        if apart(self.kernel, |kernel| class::class_of(kernel, cx, &ty))? == Class4::Zero {
            // A `ghost function` or a function to a type is the checker's: its
            // call stays as it is written.
            let value = apart(self.kernel, |kernel| eval::apply(kernel, &fun, args, at))?;
            return Ok(Next::Go(Control::Return(value)));
        }
        if self.may_not_end(id) {
            return Ok(Next::Stuck(Stuck::MayNotEnd(id)));
        }
        let Some(body) = self.body(id) else {
            return Ok(Next::Stuck(self.waiting(id, args)));
        };
        self.tick()?;
        if let Some(value) = self.globals.get(&id).cloned() {
            return self.apply(value, args, at);
        }
        self.push(Frame::Unfold { id, args, at })?;
        let env = eval::standing_env(self.kernel, id);
        Ok(Next::Go(Control::Eval(body, env)))
    }

    /// True when `term`, under `env`, is a loop that is an action, called
    /// where it is written or, with no state, standing as its result: it is
    /// no term, and runs where it is written (rule 6 of `lang.md` 1.3, 2.14).
    /// The loop is read off its term and what it closes over.
    fn loop_acts(&mut self, term: TermId, env: &Env) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let head = match store.term(term) {
            Some(Term::App(fun, _)) => fun,
            _ => term,
        };
        let Some(Term::Fix(id)) = store.term(head) else {
            return Ok(false);
        };
        apart(self.kernel, |kernel| {
            crate::action::loop_acts_at(kernel, id, env)
        })
    }

    /// The type of `fun` when it is a function written in place that the
    /// run gave to a binder, a field or a binding of a tracked function type
    /// (`lang.md` 2.5): a lambda or a local function. `None` for any other
    /// value.
    fn tracked_type(&mut self, fun: &Value, _at: Origin) -> Result<Option<Value>, Refusal> {
        Ok(self
            .tracked_values
            .get(&fun.address())
            .filter(|(kept, _)| kept.same(fun))
            .map(|(_, ty)| ty.clone()))
    }

    /// The head that stops a call of the global `id` on `arguments` that no rule
    /// computes and no body runs: a variable among the arguments, and the
    /// global otherwise.
    fn waiting(&self, id: GlobalId, args: Vec<Value>) -> Stuck {
        self.head(&Value::new(ValueKind::Global(
            id,
            few![Elim::App(args.into())],
            None,
        )))
    }

    /// The `match` `id`, under `env`, on `scrutinee`: the branch of its
    /// constructor with the fields and then the proofs of its hypotheses
    /// bound, the `zero` or `successor` branch of a literal, the branch of a tuple,
    /// or the catch-all. A stuck scrutinee stops the evaluation at its head.
    fn take_apart(
        &mut self,
        id: MatchId,
        env: Env,
        scrutinee: Value,
        at: Origin,
    ) -> Result<Next, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.malformed(at));
        };
        let branches = store.branches(data.branches);
        // What still waits here is erased: a proof, as the fuel of a loop
        // is. It is read as the checker reads erased code (`lang.md` 2.15).
        // A type of one constructor with no field has one branch, whatever
        // the proof reduces to, and nothing of it runs (`lang.md` 1.3, rule
        // 5): it is not read. A proof of an equation between two lists the
        // run builds, as a `cast` of an access a loop writes holds, would
        // otherwise be computed at each turn, over the whole list.
        let nothing_to_read = self.only_ctor(data.type_con).is_some();
        // In a run that reads its fields apart, an erased proof of one
        // constructor is not reduced either: each field is a symbol.
        let apart_here = self.apart_fields && self.erased_one_ctor(data.type_con);
        let scrutinee =
            if waits(&scrutinee) && symbol(&scrutinee).is_none() && !nothing_to_read && !apart_here
            {
                apart(self.kernel, |kernel| eval::whnf(kernel, &scrutinee))?
            } else {
                scrutinee
            };
        let taken = match scrutinee.kind() {
            ValueKind::Ctor(ctor, args, ..) => {
                let Some((params, _)) = eval::ctor_shape(self.kernel, *ctor) else {
                    return Err(self.malformed(at));
                };
                let fields = args.get(params..).unwrap_or(&[]);
                branches
                    .iter()
                    .find(|branch| branch.ctor == Some(*ctor))
                    .map(|branch| (branch, fields.to_vec()))
            }
            ValueKind::Nat(number) => {
                let builtins = self.kernel.signature.builtins();
                let (ctor, fields) = if *number == BigUint::ZERO {
                    (builtins.ctor(Known::PreludeNaturalZero), Vec::new())
                } else {
                    let pred = number - 1u32;
                    (
                        builtins.ctor(Known::PreludeNaturalSuccessor),
                        vec![Value::new(ValueKind::Nat(pred))],
                    )
                };
                branches
                    .iter()
                    .find(|branch| ctor.is_some() && branch.ctor == ctor)
                    .map(|branch| (branch, fields))
            }
            ValueKind::Tuple(fields) => branches
                .iter()
                .find(|branch| branch.ctor.is_none())
                .map(|branch| (branch, fields.to_vec())),
            // A proof of a type of one constructor with no field, `Equal`, is
            // taken apart with nothing to read: its branch is the only one
            // (`lang.md` 2.6), and the proof, erased, is never run.
            _ => match self.only_ctor(data.type_con) {
                Some(ctor) => branches
                    .iter()
                    .find(|branch| branch.ctor == Some(ctor))
                    .map(|branch| (branch, Vec::new())),
                None => match self.token_fields(data.type_con, &scrutinee, at)? {
                    Some((ctor, fields)) if apart_here => {
                        self.apart.extend(fields.iter().filter_map(symbol));
                        branches
                            .iter()
                            .find(|branch| branch.ctor == Some(ctor))
                            .map(|branch| (branch, fields))
                    }
                    Some((ctor, fields)) => branches
                        .iter()
                        .find(|branch| branch.ctor == Some(ctor))
                        .map(|branch| (branch, fields)),
                    None => return Ok(Next::Stuck(self.head(&scrutinee))),
                },
            },
        };
        self.tick()?;
        let control = match (taken, data.default) {
            (Some((branch, fields)), _) => {
                // The body stands under the fields and then the hypotheses of
                // its branch (`lang.md` 2.6).
                let env = env.extend(&fields);
                let hypotheses = branch.hypotheses;
                let proofs = apart(self.kernel, |kernel| {
                    crate::matching::proofs(kernel, &env, hypotheses, at)
                })?;
                Control::Eval(branch.body, env.extend(&proofs))
            }
            (None, Some(default)) => Control::Eval(default, env),
            (None, None) => return Err(self.kernel.refuse_at(data.scrutinee, Why::NoBranch)),
        };
        Ok(Next::Go(control))
    }

    /// The one constructor of the type former, when it has exactly one and
    /// that one has no field.
    fn only_ctor(
        &self,
        type_con: Option<lus_term::ids::TypeConId>,
    ) -> Option<lus_term::ids::CtorId> {
        let decl = self.kernel.signature.type_con(type_con?)?;
        let &[only] = decl.ctors.as_slice() else {
            return None;
        };
        let fields = self.kernel.signature.ctor(only)?.own_fields;
        (self.kernel.store.telescope_len(fields) == 0).then_some(only)
    }

    /// Whether a type former is declared `ghost` and has exactly one
    /// constructor, whatever its fields.
    fn erased_one_ctor(&self, type_con: Option<lus_term::ids::TypeConId>) -> bool {
        type_con
            .and_then(|id| self.kernel.signature.type_con(id))
            .is_some_and(|decl| decl.class == Some(Class::Zero) && decl.ctors.len() == 1)
    }

    /// The fields of a scrutinee with nothing to read, of a type of one
    /// constructor: a token, or a proof of a type declared `ghost` that did not
    /// reduce, as the fuel of a loop past its first turn (`lang.md` 2.8).
    /// Nothing of either is in the program (rule 5 of 1.3), so each field
    /// is a symbol of its own, and the run goes on in the only branch.
    fn token_fields(
        &mut self,
        type_con: Option<lus_term::ids::TypeConId>,
        scrutinee: &Value,
        at: Origin,
    ) -> Result<Option<(lus_term::ids::CtorId, Vec<Value>)>, Refusal> {
        let Some(decl) = type_con.and_then(|id| self.kernel.signature.type_con(id)) else {
            return Ok(None);
        };
        if symbol(scrutinee).is_none() && decl.class != Some(Class::Zero) {
            return Ok(None);
        }
        let &[only] = decl.ctors.as_slice() else {
            return Ok(None);
        };
        let Some((_, count)) = eval::ctor_shape(self.kernel, only) else {
            return Err(self.malformed(at));
        };
        let mut fields = Vec::with_capacity(count);
        for _ in 0..count {
            fields.push(eval::new_value(self.kernel, at)?);
        }
        Ok(Some((only, fields)))
    }

    /// The head that keeps a stuck value from reducing. A builtin or a
    /// machine extern waits on its arguments, so a stuck argument is the
    /// head that stopped it.
    fn head(&self, value: &Value) -> Stuck {
        let kernel = &*self.kernel;
        let mut at = value.clone();
        // A stuck argument is smaller than the call that holds it, so the
        // walk ends; the bound keeps a malformed value from looping.
        for _ in 0..eval::MAX_DEPTH {
            let next = match at.kind() {
                ValueKind::Var(lvl, _) => return Stuck::Variable(*lvl),
                ValueKind::Global(id, spine, ..) => {
                    let Some(decl) = kernel.signature.global(*id) else {
                        return Stuck::Other;
                    };
                    if self.may_not_end(*id) {
                        return Stuck::MayNotEnd(*id);
                    }
                    let computed = eval::machine(kernel, *id).is_some()
                        || eval::is_literal_builtin(kernel, *id);
                    // An extern with no equation is named, but a variable
                    // among its arguments is the better name for what stops
                    // it. A symbol of the run, an address or a token, is no
                    // variable of the program: what is stuck on it is the
                    // extern (`lang.md` 2.15).
                    let waiting = match spine.first() {
                        Some(Elim::App(args)) if computed => args
                            .iter()
                            .find(|arg| stuck_value(arg) && symbol(arg).is_none())
                            .cloned(),
                        Some(Elim::App(args)) if decl.lacks_body() => args
                            .iter()
                            .find(|arg| {
                                matches!(arg.kind(), ValueKind::Var(..)) && symbol(arg).is_none()
                            })
                            .cloned(),
                        _ => None,
                    };
                    match waiting {
                        Some(arg) => arg,
                        None if decl.kind == GlobalKind::Extern || decl.lacks_body() => {
                            return Stuck::Extern(*id);
                        }
                        None => return Stuck::Other,
                    }
                }
                ValueKind::Fix(id, ..) => {
                    let opaque = kernel
                        .store
                        .fix_data(*id)
                        .is_some_and(|data| data.unfold == Unfold::Opaque);
                    return if opaque {
                        Stuck::Unbounded(*id)
                    } else {
                        Stuck::Other
                    };
                }
                _ => return Stuck::Other,
            };
            at = next;
        }
        Stuck::Other
    }

    /// Reads the result back: every part of it that runs, by the class of its
    /// type, is a value form (`lang.md` 2.15). A part of class `ghost` is not
    /// looked at: a proof in it may stay stuck. The walk keeps its own list
    /// of what is left, so a long list costs no stack, and reads a part shared
    /// in many places once. It gives the head of the first part that is no
    /// value form, or `None`.
    fn read_back(&mut self, value: &Value, ty: &Value) -> Result<Option<Stuck>, Refusal> {
        let store = self.kernel.store;
        let cx = self.cx;
        let mut todo: Vec<(Value, Value)> = vec![(value.clone(), ty.clone())];
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        while let Some((value, ty)) = todo.pop() {
            let class = apart(self.kernel, |kernel| class::class_of(kernel, cx, &ty))?;
            if class == Class4::Zero || !seen.insert(value.address()) {
                continue;
            }
            match value.kind() {
                ValueKind::Integer(..)
                | ValueKind::Nat(_)
                | ValueKind::Str(_)
                | ValueKind::Sort(..)
                | ValueKind::Pi(..)
                | ValueKind::TupleTy(..)
                | ValueKind::TypeCon(..)
                | ValueKind::Lam(..) => {}
                // The name of a function, or an extern value with a size. A
                // constant is never left bare by the run.
                ValueKind::Global(id, spine, ..) if spine.is_empty() => {
                    let declared = self
                        .kernel
                        .signature
                        .global(*id)
                        .is_some_and(|decl| decl.lacks_body());
                    if self.may_not_end(*id) && !self.is_function(*id)? {
                        return Ok(Some(Stuck::MayNotEnd(*id)));
                    }
                    if !declared && !self.is_function(*id)? {
                        return Ok(Some(Stuck::Other));
                    }
                }
                // An address inside static memory: a symbol and a constant
                // offset (`lang.md` 2.15).
                _ if crate::statics::is_address_value(self.kernel, &value)? => {}
                // A float literal: `from_bits` of an integer literal, or the
                // field `x` of it (`lang.md` 2.11).
                _ if apart(self.kernel, |kernel| {
                    crate::floats::is_literal(kernel, &value)
                })? => {}
                // A vector constant: a call of `splat` or `insert` of value
                // form, or its field (`lang.md` 2.15).
                _ if apart(self.kernel, |kernel| {
                    crate::vectors::is_value(kernel, &value)
                })? => {}
                // A local function, which captures no runtime variable.
                ValueKind::Fix(id, _, spine)
                    if spine.is_empty()
                        && !eval::is_stateless_loop(self.kernel, *id)
                        && store
                            .fix_data(*id)
                            .is_some_and(|data| data.unfold == Unfold::Transparent) => {}
                ValueKind::Ctor(ctor, args, instance) => {
                    let parts = self.ctor_parts(*ctor, args, instance)?;
                    todo.extend(parts);
                }
                ValueKind::Tuple(fields) => {
                    let ty = apart(self.kernel, |kernel| eval::whnf(kernel, &ty))?;
                    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
                        return Ok(Some(Stuck::Other));
                    };
                    let list = eval::binders(self.kernel, telescope, self.at)?;
                    if list.len() != fields.len() {
                        return Err(self.malformed(self.at));
                    }
                    for (at, (binder, field)) in list.iter().zip(fields).enumerate() {
                        if binder.written == Written::Ghost {
                            continue;
                        }
                        let before = fields.get(..at).unwrap_or(&[]);
                        let field_ty = apart(self.kernel, |kernel| {
                            eval::binder_type(kernel, telescope, binder, before)
                        })?;
                        todo.push((field.clone(), field_ty));
                    }
                }
                _ => return Ok(Some(self.head(&value))),
            }
        }
        Ok(None)
    }

    /// The fields of a constructor applied to its parameters and fields, each
    /// with its type at them, but the ghosts. A constructor that waits for
    /// more is a function, and has no part to read.
    fn ctor_parts(
        &mut self,
        ctor: lus_term::ids::CtorId,
        args: &[Value],
        instance: &crate::value::Instance,
    ) -> Result<Vec<(Value, Value)>, Refusal> {
        let store = self.kernel.store;
        let Some((params, count)) = eval::ctor_shape(self.kernel, ctor) else {
            return Err(self.malformed(self.at));
        };
        if args.len() != params + count {
            return Ok(Vec::new());
        }
        let Some(fields) = self
            .kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| store.telescope(decl.own_fields))
        else {
            return Err(self.malformed(self.at));
        };
        let mut parts = Vec::with_capacity(count);
        for (at, binder) in fields.iter().enumerate() {
            if binder.written == Written::Ghost {
                continue;
            }
            let before = args.get(..params + at).unwrap_or(&[]);
            // The field types stand at the levels of the instance.
            let base = apart(self.kernel, |kernel| {
                let type_con = kernel.signature.ctor(ctor).map(|decl| decl.type_con);
                Ok(type_con.map(|id| eval::former_env(kernel, id, instance)))
            })?
            .unwrap_or_default();
            let env = base.extend(before);
            let ty = apart(self.kernel, |kernel| eval::eval(kernel, &env, binder.ty))?;
            if let Some(field) = args.get(params + at) {
                parts.push((field.clone(), ty));
            }
        }
        Ok(parts)
    }
}

/// The variable at the head of a symbol: an address or a token the machine
/// made, or a part of one. No context is as deep as its level.
fn symbol(value: &Value) -> Option<Lvl> {
    match value.kind() {
        ValueKind::Var(lvl, _) if lvl.0 >= FIRST_PLACEHOLDER => Some(*lvl),
        _ => None,
    }
}

/// The variable an address is: a symbol with nothing waiting on it.
fn address(value: &Value) -> Option<Lvl> {
    match value.kind() {
        ValueKind::Var(lvl, spine) if lvl.0 >= FIRST_PLACEHOLDER && spine.is_empty() => Some(*lvl),
        _ => None,
    }
}

/// A global with nothing waiting on it.
fn bare(id: GlobalId) -> Value {
    Value::new(ValueKind::Global(id, Few::new(), None))
}

/// True when a value is stuck: a head that waits, with what waits on it.
fn stuck_value(value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Var(..) | ValueKind::Global(..) | ValueKind::Fix(..) | ValueKind::Decided(..)
    )
}

/// True when `value` is a function written in place: a lambda or a local
/// function, whose kind is the kind of the type it is given as (`lang.md`
/// 2.5).
fn written_function(value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Lam(_, Closure::Term { .. }) | ValueKind::Fix(..)
    )
}
