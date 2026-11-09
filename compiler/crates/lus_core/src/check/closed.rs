//! What the checker can compute, and what it has to be told to (`lang.md`
//! 2.15).
//!
//! **The table.** A definition never reduces when it mentions an `external`
//! function with no equation or a definition that may not end, itself or
//! through what it mentions. It is read off the terms as they are written,
//! like the table of what may not end (`lang.md` 2.8): a mention is enough,
//! because whether a call reduces is read off signatures and never off a
//! run. The table is filled on demand, while definitions are still being
//! elaborated. A definition that is not written yet reads as one that
//! reduces, and an answer that rests on it is worked out again the next time
//! it is asked; a cycle of forward declarations is answered as a whole.
//!
//! **Closed computations.** A maximal subterm of runtime code, of class `linear`
//! or `free`, that mentions no runtime variable, is not a value form and
//! reaches nothing that never reduces is a closed computation: without
//! `constant` it is LUS2028. The walk finds each one. A runtime variable is a
//! parameter, a loop state or a name a pattern binds from a value that is not
//! closed, of a class that is not `ghost`; a key and an erased binder are not
//! one, and a binding of a closed value is closed.

use std::collections::BTreeMap;

use crate::check::action::binds_a_new_value;
use crate::check::close_over_group;
use crate::check::typing::{
    Locals, callee_binders_at, class_at, enter_branch_at, leave_branch, type_of_at,
};
use crate::class::{Locals as ClassLocals, class_of};
use crate::eval::{Cx, Unfolding, eval_at, force_at, force_at_with, open_telescope};
use crate::level::LevelGraph;
use crate::value::{Env, Value};
use lus_term::children::push_children;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, GlobalId, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, Term, Unfold, Written};

/// What is known of one global.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Facts {
    /// It may not end (`lang.md` 2.8).
    may_not_end: bool,
    /// It never reduces: it reaches an `external` function with no equation
    /// or a definition that may not end.
    blocked: bool,
}

/// The table of what never reduces, by global, filled as it is asked. It
/// keeps final answers only.
///
/// # Invariants
///
/// An entry is never changed once it is there, except by [`Table::clear`].
/// A global whose answer rests on a definition with no body yet gets no
/// entry, so it is worked out again at the next question.
#[derive(Clone, Default, Debug)]
pub struct Table {
    facts: BTreeMap<GlobalId, Facts>,
}

impl Table {
    /// An empty table.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn new() -> Table {
        Table::default()
    }

    /// Forgets every answer: a body was set or changed.
    ///
    /// # Cost
    ///
    /// Linear in the number of answers kept, which it drops. Every answer
    /// is asked again afterwards, so a caller that clears the table for each
    /// definition it sets makes the next question read every global it
    /// reaches again.
    pub fn clear(&mut self) {
        self.facts.clear();
    }

    /// Whether the global may not end: its body holds an `unbounded` loop or
    /// mentions what may not end (`lang.md` 2.8).
    ///
    /// # Cost
    ///
    /// One [`Table::facts`]: a lookup when the answer is kept, else a walk of
    /// the body of every global the question reaches that has no final
    /// answer, each once, and rounds over those globals until the answers
    /// stop growing.
    ///
    /// # Called by
    ///
    /// `lus_elab::call::call`, `lus_elab::constant::run`.
    pub fn may_not_end<'r>(&mut self, cx: &Cx<'r>, id: GlobalId) -> Result<bool, CoreError> {
        Ok(self.facts(cx, id)?.may_not_end)
    }

    /// Whether the global never reduces: it is or mentions an `external` with
    /// no equation or a definition that may not end.
    ///
    /// # Cost
    ///
    /// The same as [`Table::may_not_end`]: one [`Table::facts`].
    ///
    /// # Called by
    ///
    /// `crate::check::closed::Walk::visit`.
    pub fn blocked<'r>(&mut self, cx: &Cx<'r>, id: GlobalId) -> Result<bool, CoreError> {
        Ok(self.facts(cx, id)?.blocked)
    }

    /// The answer for one global. Every global it reaches that has no final
    /// answer is read once, and the answers over a cycle of forward
    /// declarations are the least fixed point: a member never reduces when
    /// some member reaches what never reduces. An answer that reaches a
    /// definition with no body yet is not kept, since the body may change it.
    fn facts<'r>(&mut self, cx: &Cx<'r>, id: GlobalId) -> Result<Facts, CoreError> {
        lus_term::read_set::note(|| {
            lus_term::read_set::Read::Derived(lus_term::read_set::Derived::Closed, id)
        });
        let was = lus_term::read_set::pause();
        let found = self.facts_of(cx, id);
        lus_term::read_set::resume(was);
        found
    }

    /// What [`Table::facts`] answers, with nothing noted.
    fn facts_of<'r>(&mut self, cx: &Cx<'r>, id: GlobalId) -> Result<Facts, CoreError> {
        if let Some(facts) = self.facts.get(&id) {
            return Ok(*facts);
        }
        let mut order: Vec<GlobalId> = Vec::new();
        let mut index: BTreeMap<GlobalId, usize> = BTreeMap::new();
        let mut nodes: Vec<Pending> = Vec::new();
        let mut todo = vec![id];
        while let Some(global) = todo.pop() {
            if index.contains_key(&global) || self.facts.contains_key(&global) {
                continue;
            }
            let node = self.pending(cx, global)?;
            todo.extend(node.mentions.iter().rev().copied());
            index.insert(global, nodes.len());
            order.push(global);
            nodes.push(node);
        }
        // Every answer starts from what the global is on its own and only
        // grows.
        let mut current: Vec<(Facts, bool)> =
            nodes.iter().map(|node| (node.own, node.open)).collect();
        close_over_group(
            &mut current,
            nodes.len(),
            |_, _| false,
            |current, at| -> Result<bool, CoreError> {
                let Some(node) = nodes.get(at) else {
                    return Ok(false);
                };
                let mut facts = node.own;
                let mut open = node.open;
                for other in &node.mentions {
                    let Some((found, other_open)) =
                        index.get(other).and_then(|other| current.get(*other))
                    else {
                        continue;
                    };
                    facts.may_not_end = facts.may_not_end || found.may_not_end;
                    facts.blocked = facts.blocked || found.blocked;
                    open = open || *other_open;
                }
                facts.blocked = facts.blocked || facts.may_not_end;
                let Some(slot) = current.get_mut(at) else {
                    return Ok(false);
                };
                let grew = *slot != (facts, open);
                *slot = (facts, open);
                Ok(grew)
            },
        )?;
        for (global, (facts, open)) in order.iter().zip(&current) {
            if !open {
                self.facts.insert(*global, *facts);
            }
        }
        index
            .get(&id)
            .and_then(|at| current.get(*at))
            .map(|(facts, _)| *facts)
            .ok_or(CoreError::BadId)
    }

    /// What one global is on its own, with the final answers of what it
    /// mentions folded in, and what it mentions that has no final answer.
    fn pending<'r>(&self, cx: &Cx<'r>, id: GlobalId) -> Result<Pending, CoreError> {
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let mut node = match (decl.kind, decl.body()) {
            (GlobalKind::Extern, _) => Pending {
                own: Facts {
                    may_not_end: false,
                    blocked: no_equation(cx, id)?,
                },
                mentions: Vec::new(),
                open: false,
            },
            // A definition that failed, or a forward declaration whose body
            // is not checked yet.
            (GlobalKind::Def, None) => Pending {
                own: Facts {
                    may_not_end: decl.unfold == Unfold::Opaque,
                    blocked: false,
                },
                mentions: Vec::new(),
                open: true,
            },
            (GlobalKind::Def, Some(body)) => {
                let (mentioned, opaque) = mentions(cx, body)?;
                let mut own = Facts {
                    may_not_end: opaque || decl.unfold == Unfold::Opaque,
                    blocked: false,
                };
                let mut rest = Vec::new();
                for other in mentioned {
                    if other == id {
                        continue;
                    }
                    match self.facts.get(&other) {
                        Some(found) => {
                            own.may_not_end = own.may_not_end || found.may_not_end;
                            own.blocked = own.blocked || found.blocked;
                        }
                        None => rest.push(other),
                    }
                }
                Pending {
                    own,
                    mentions: rest,
                    open: false,
                }
            }
        };
        node.own.blocked = node.own.blocked || node.own.may_not_end;
        Ok(node)
    }
}

/// One global of a question to the table that has no final answer yet.
struct Pending {
    /// What the global is on its own, with the final answers of what it
    /// mentions folded in.
    own: Facts,
    /// The globals it mentions that have no final answer yet.
    mentions: Vec<GlobalId>,
    /// It is a definition with no body yet.
    open: bool,
}

/// True for an `external` that runs and has no equation: a function that is
/// not a `ghost function` and not one of the externs the checker computes
/// (`lang.md` 2.11 and 2.15), or a declared value of a class that runs,
/// whose value only the linker knows.
///
/// # Cost
///
/// Evaluates and forces the declared type of the global once, then one
/// [`class_of`] of it. Reads no body.
///
/// # Called by
///
/// [`Table::pending`].
pub fn no_equation<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<bool, CoreError> {
    let builtins = cx.signature().builtins();
    if builtins.computed(id).is_some() {
        return Ok(false);
    }
    // The checker runs these two in its own memory, and these two give a
    // vector literal on closed operands (`lang.md` 2.15).
    if [
        Known::MemoryCheckerHeap,
        Known::MemoryCloseCheckerHeap,
        Known::SimdSplat,
        Known::SimdInsert,
    ]
    .iter()
    .any(|known| builtins.global(*known) == Some(id))
    {
        return Ok(false);
    }
    let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
    let ty = force_at(cx, eval_at(cx, &Env::empty(), decl.ty, 0)?, 0)?;
    // A declared value that runs is a symbol the linker resolves: nothing
    // could compute with it, as with a function that has no equation.
    if matches!(ty, Value::Sort(..)) {
        return Ok(false);
    }
    Ok(class_of(cx, ClassLocals::closed_in(cx), &ty)?
        .counts_as()
        .in_program())
}

/// Every global a term mentions, and whether it holds an `unbounded` loop.
/// The walk keeps its own stack, so a deep term is no deep recursion. A name
/// given as a field of a constructor or a tuple is held, and no mention
/// (`lang.md` 2.8).
///
/// # Cost
///
/// Walks the term once, and each node a second time to tell its held fields.
///
/// # Called by
///
/// `crate::check::closed::Table::pending`.
fn mentions<'r>(cx: &Cx<'r>, term: TermId) -> Result<(Vec<GlobalId>, bool), CoreError> {
    let store = cx.store();
    let mut found = Vec::new();
    let mut opaque = false;
    let mut todo = vec![term];
    let mut parts = Vec::new();
    while let Some(term) = todo.pop() {
        let node = store.term(term).ok_or(CoreError::BadId)?;
        match node {
            Term::Global(id, ..) => {
                if !found.contains(&id) {
                    found.push(id);
                }
            }
            Term::Fix(id) => {
                let data = store.fix_data(id).ok_or(CoreError::BadId)?;
                opaque = opaque || data.unfold == Unfold::Opaque;
            }
            _ => {}
        }
        parts.clear();
        push_children(store, cx.signature(), node, &mut parts)?;
        // A field of a constructor or a tuple that is the name of a
        // definition is held, and runs nothing: a record that holds one that
        // may not end reduces, and a projection of that field stops at it
        // (`lang.md` 2.8).
        let held = |child: TermId| match node {
            Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(..))) => {
                store.terms(args).contains(&child)
                    && matches!(store.term(child), Some(Term::Global(..)))
            }
            Term::Tuple(_, fields) => {
                store.terms(fields).contains(&child)
                    && matches!(store.term(child), Some(Term::Global(..)))
            }
            _ => false,
        };
        // The default of a binder is put in at each call that leaves the
        // binder out, and is read there (`lang.md` 2.3), as the table of
        // what may not end reads it.
        todo.extend(
            parts
                .iter()
                .filter(|child| !child.default && !held(child.term))
                .map(|child| child.term),
        );
    }
    Ok((found, opaque))
}

// ---- closed computations ------------------------------------------------------

/// A closed computation written without `constant` (LUS2028).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Computation {
    /// The subterm.
    pub term: TermId,
    /// Where it is written.
    pub origin: Origin,
}

/// Whether a term is an address inside static memory, written as a value
/// form (`lang.md` 2.15): a declared value or the name of a cell of static
/// memory, `.pointer` of a constant, or the address of a field or of an
/// element at a number inside one of those three. The linker resolves it:
/// a symbol and a constant offset.
///
/// # Cost
///
/// Follows the chain of fields and `at_cell` indexes from the term down to
/// its base, one node at a time, at most `MAX_DEPTH` steps. Evaluates
/// nothing and allocates nothing.
///
/// # Mirrors
///
/// `lus_kernel::statics::is_address_form` checks this again: a term written as
/// an address inside static memory is a value form (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::check::usage::Walk::counted`, `lus_elab::memory::static_element`.
pub fn is_static_address<'r>(cx: &Cx<'r>, term: TermId) -> bool {
    let store = cx.store();
    let mut at = term;
    for _ in 0..MAX_DEPTH {
        match store.term(at) {
            Some(Term::Global(id, ..)) => {
                return cx.signature().global(id).is_some_and(|decl| {
                    decl.kind == GlobalKind::Extern
                        && decl.lacks_body()
                        && !matches!(store.term(decl.ty), Some(Term::Pi(..)))
                });
            }
            Some(Term::Form(form)) => match store.form(form) {
                Some(lus_term::term::Form::ConstantRef(_) | lus_term::term::Form::ValueRef(..)) => {
                    return true;
                }
                Some(
                    lus_term::term::Form::Field(base, ..)
                    | lus_term::term::Form::Arm(base, ..)
                    | lus_term::term::Form::View(base, _)
                    | lus_term::term::Form::At(base, _),
                ) => at = base,
                _ => return false,
            },
            Some(Term::App(head, args)) => {
                let at_cell = cx.signature().builtins().global(Known::MemoryAtCell);
                let Some(Term::Global(id, ..)) = store.term(head) else {
                    return false;
                };
                let &[_, _, base, index] = store.terms(args) else {
                    return false;
                };
                if Some(id) != at_cell || !matches!(store.term(index), Some(Term::Nat(_))) {
                    return false;
                }
                at = base;
            }
            _ => return false,
        }
    }
    false
}

/// The same of a value: an address inside static memory, as the checker
/// computed it. A declared value or the name of a cell is a global with
/// nothing applied, which is a value form already.
///
/// # Cost
///
/// Follows the chain of fields and `at_cell` calls of the value, at most
/// `MAX_DEPTH` steps, with a [`force_at_with`] or a [`force_at`] for each
/// step. It forces only the address along the chain and not the index
/// beyond reading it as a number.
///
/// # Mirrors
///
/// `lus_kernel::statics::is_address_value` checks this again: a value that is
/// an address inside static memory is a value form (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::strict::Run::form`.
pub fn is_static_address_value<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    use crate::value::{Elim, FormValue, Head, UnfoldHead};
    let at_cell = cx.signature().builtins().global(Known::MemoryAtCell);
    // Each address is forced, but a call of `at_cell` is kept as it is
    // written: its index says which element.
    let forced = |value: Value<'r>| -> Result<Value<'r>, CoreError> {
        match force_at_with(cx, value, rec, Unfolding::No)? {
            Value::Unfold(UnfoldHead::Global(id, levels), spine, work) if Some(id) == at_cell => {
                Ok(Value::Unfold(UnfoldHead::Global(id, levels), spine, work))
            }
            other => force_at(cx, other, rec),
        }
    };
    let mut at = forced(*value)?;
    for _ in 0..MAX_DEPTH {
        let outer = match &at {
            Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => {
                return Ok(cx.signature().global(*id).is_some_and(|decl| {
                    decl.kind == GlobalKind::Extern
                        && decl.lacks_body()
                        && !matches!(cx.store().term(decl.ty), Some(Term::Pi(..)))
                }));
            }
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &**form {
                FormValue::ConstantRef(_) | FormValue::ValueRef(..) => return Ok(true),
                FormValue::Field(base, ..) | FormValue::Arm(base, ..) => *base,
                _ => return Ok(false),
            },
            Value::Rigid(Head::Global(id, ..), spine)
            | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)
                if Some(*id) == at_cell =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                let [_, _, base, index] = &args[..] else {
                    return Ok(false);
                };
                if !matches!(force_at(cx, *index, rec)?, Value::Nat(_)) {
                    return Ok(false);
                }
                *base
            }
            _ => return Ok(false),
        };
        at = forced(outer)?;
    }
    Ok(false)
}

/// What one subterm is, for the rule of `lang.md` 2.15.
#[derive(Clone, Default)]
struct Info {
    /// The lowest level of a runtime variable it mentions, when it mentions
    /// one. A variable bound inside it has a level past its depth and is
    /// dropped when its binder is left.
    free: Option<u32>,
    /// It is a value form: nothing in it computes.
    form: bool,
    /// It reaches what never reduces, so it runs as written.
    reaches: bool,
    /// It reads an erased variable, or names an erased global, where it runs:
    /// closed, and still no value, so a pattern on it binds nothing known.
    ghostly: bool,
    /// The closed computations inside it, when it is not one itself.
    found: Vec<Computation>,
}

impl Info {
    fn leaf(form: bool) -> Info {
        Info {
            free: None,
            form,
            reaches: false,
            ghostly: false,
            found: Vec::new(),
        }
    }

    fn closed(&self) -> bool {
        self.free.is_none()
    }

    /// Drops the variables bound at `depth` or past it.
    fn leave(mut self, depth: u32) -> Info {
        self.free = self.free.filter(|level| *level < depth);
        self
    }
}

/// The closed computations of the runtime code of a definition's value. The
/// value stands in no scope; `runs` says whether it is itself in a runtime
/// position, which a value of class `ghost` is not. `skip` names the origins of
/// what `constant` already gave a value.
///
/// # Cost
///
/// Walks the value once with [`Walk::visit`], visiting each node once, and
/// evaluates as it goes. At every call it types the callee with
/// [`type_of_at`], evaluates every argument with [`eval_at`] and classifies the
/// binders of the callee; at every `match` it types the scrutinee; at every
/// binding it evaluates the type and the value. A subterm found to be a
/// closed computation is typed once more with [`type_of_at`] in
/// [`Walk::finish`], except the body of a block just left, whose type the
/// walk kept. An argument is therefore evaluated once for each call that
/// encloses it, so a nest of calls `n` deep evaluates the innermost
/// arguments `n` times; what that costs depends on [`eval_at`]. It asks
/// [`Table::blocked`] of each global it meets, which reads a global's body
/// only until the table holds a final answer for it, and
/// `crate::check::erased::erased_by_type` of each.
///
/// # Mirrors
///
/// `lus_kernel::typing::is_closed` checks this again: a term that mentions no
/// runtime variable is closed (`lang.md` 2.15).
/// `lus_kernel::typing::is_value_form` checks this again: a term in which
/// nothing computes is a value form (`lang.md` 2.15).
///
/// # Called by
///
/// `lus_elab::constant::closed_computations`.
pub fn closed_computations<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    table: &mut Table,
    value: TermId,
    skip: &dyn Fn(Origin) -> bool,
) -> Result<Vec<Computation>, CoreError> {
    let mut walk = Walk {
        locals: Locals::new(cx.region()),
        cx,
        levels,
        table,
        runtime: Vec::new(),
        ghost: Vec::new(),
        reaching: Vec::new(),
        skip,
        read: None,
        typed: None,
    };
    let info = walk.visit(value, 0)?;
    walk.finish(value, info)
}

struct Walk<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    table: &'a mut Table,
    locals: Locals<'r>,
    /// For each level, whether it is a runtime variable.
    runtime: Vec<bool>,
    /// For each level, whether it is an erased variable.
    ghost: Vec<bool>,
    /// For each level, whether its value reaches what never reduces: the
    /// checker knows no value of it, so what reads it runs as written.
    reaching: Vec<bool>,
    skip: &'a dyn Fn(Origin) -> bool,
    /// The type the last [`Walk::finish`] read, when it read one.
    read: Option<Value<'r>>,
    /// The type of the binding the walk left last, when it is known.
    typed: Option<Typed<'r>>,
}

/// The type of a binding, read off its body while the walk stood under it.
///
/// A binding has the type its body has under it, and the walk brings a
/// name into scope as typing does: a variable for a new value, and its
/// value for any other. So the type the walk read of the body is the type
/// of the binding where the same locals and the same local definitions
/// stand, and a block of bindings is typed once and not once from each of
/// them.
struct Typed<'r> {
    /// The binding.
    term: TermId,
    /// How many locals stood around it.
    len: usize,
    /// The innermost local definition in force around it.
    defs: Option<crate::eval::DefStamp>,
    /// Its type.
    ty: Value<'r>,
}

impl<'r> Walk<'_, 'r> {
    fn depth(&self) -> u32 {
        self.locals.depth().0
    }

    fn push_bound(&mut self, ty: Value<'r>, runtime: bool) {
        self.locals.push_bound(ty);
        self.push_flags(runtime, false, false);
    }

    /// The flags of a binder `locals` took.
    fn push_flags(&mut self, runtime: bool, ghost: bool, reaching: bool) {
        self.runtime.push(runtime);
        self.ghost.push(ghost);
        self.reaching.push(reaching);
    }

    fn truncate(&mut self, len: usize) {
        self.locals.truncate(len);
        self.runtime.truncate(len);
        self.ghost.truncate(len);
        self.reaching.truncate(len);
    }

    fn origin(&self, term: TermId) -> Origin {
        self.cx.store().origin(term).unwrap_or(Origin::CHECKER)
    }

    /// The closed computations a runtime subterm gives where it stands: its
    /// own when it is one, the ones inside it otherwise.
    fn finish(&mut self, term: TermId, info: Info) -> Result<Vec<Computation>, CoreError> {
        // A ghost read where the program runs is the error of usage, and no
        // value the checker could compute.
        if !info.closed() || info.reaches || info.form || info.ghostly {
            return Ok(info.found);
        }
        // A loop called at its start values is named by the loop, and not by
        // the place of its call, which is where its first start value
        // stands.
        let origin = match self.cx.store().term(term) {
            Some(Term::App(fun, _))
                if matches!(self.cx.store().term(fun), Some(Term::Fix(_)))
                    && !self.origin(fun).is_checker() =>
            {
                self.origin(fun)
            }
            _ => self.origin(term),
        };
        if (self.skip)(origin) {
            return Ok(info.found);
        }
        let ty = match self.typed.take() {
            Some(typed)
                if typed.term == term
                    && typed.len == self.locals.len()
                    && typed.defs == self.cx.innermost_def() =>
            {
                typed.ty
            }
            _ => type_of_at(self.cx, self.levels, &mut self.locals, term, 0)?,
        };
        self.read = Some(ty);
        if !class_at(self.cx, &self.locals, Written::None, &ty)?.in_program() {
            return Ok(Vec::new());
        }
        Ok(vec![Computation { term, origin }])
    }

    /// A node whose runtime parts are `parts`: closed when they all are,
    /// reaching when one does, and holding the computations of the parts
    /// that are not subsumed by the node itself.
    fn combine(&mut self, parts: Vec<(TermId, Info)>, form: bool) -> Result<Info, CoreError> {
        let free = parts.iter().filter_map(|(_, info)| info.free).min();
        let reaches = parts.iter().any(|(_, info)| info.reaches);
        let ghostly = parts.iter().any(|(_, info)| info.ghostly);
        let all_forms = parts.iter().all(|(_, info)| info.form);
        let mut info = Info {
            free,
            form: form && all_forms,
            reaches,
            ghostly,
            found: Vec::new(),
        };
        if info.closed() && !info.reaches && !info.form && !info.ghostly {
            // The node is a closed computation itself: what is inside it is
            // part of it.
            return Ok(info);
        }
        for (term, part) in parts {
            let found = self.finish(term, part)?;
            info.found.extend(found);
        }
        Ok(info)
    }

    fn visit(&mut self, term: TermId, rec: u32) -> Result<Info, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match self.cx.store().term(term).ok_or(CoreError::BadId)? {
            // A memory term and a built-in form of memory need a cell, which
            // no constant has (`lang.md` 2.15): each runs as written.
            Term::Array(..) | Term::List(..) | Term::Repeat(..) | Term::Form(_) => Ok(Info {
                reaches: true,
                ..Info::leaf(false)
            }),
            // The checker computed it already: its value form stands here.
            Term::Const(..) => Ok(Info::leaf(true)),
            // A cast is its value: nothing of the types or the proof runs
            // (`lang.md` 1.5).
            Term::Cast(parts) => {
                let data = self.cx.store().cast(parts).ok_or(CoreError::BadId)?;
                self.visit(data.value, next)
            }
            Term::Var(ix) => {
                let level =
                    lus_term::ids::Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
                let runtime = self.runtime.get(level.0 as usize).copied().unwrap_or(false);
                let ghostly = self.ghost.get(level.0 as usize).copied().unwrap_or(false);
                let reaches = self
                    .reaching
                    .get(level.0 as usize)
                    .copied()
                    .unwrap_or(false);
                Ok(Info {
                    free: runtime.then_some(level.0),
                    ghostly,
                    reaches,
                    ..Info::leaf(true)
                })
            }
            Term::Global(id, ..) => {
                // A call of an action is no term, so it never reduces and
                // runs as written (rule 6 of `lang.md` 1.3, and 2.15).
                let reaches =
                    self.cx.signature().is_action(id) || self.table.blocked(self.cx, id)?;
                // A global erased by its type, mentioned where the program
                // runs, is the error of usage (LUS4002), and no value the
                // checker computes: a definition, and an `external` such as
                // `choice` of `classical.lus` too, which has no equation and
                // which `no_equation` leaves out since it runs nowhere
                // (`lang.md` 1.2, 2.15).
                let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
                let ghostly = super::erased::erased_by_type(self.cx, decl.ty)?;
                Ok(Info {
                    reaches,
                    ghostly,
                    ..Info::leaf(true)
                })
            }
            Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Meta(_)
            | Term::MetaIn(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_)
            // A proof: nothing of it runs.
            | Term::Ap(_) => Ok(Info::leaf(true)),
            Term::Lam(telescope, body) => {
                let inner = self.function(telescope, None, body, next)?;
                Ok(Info {
                    form: true,
                    ..inner
                })
            }
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                let stateless = data.kind == FixKind::Loop
                    && self.cx.store().telescope_len(data.telescope) == 0;
                let inner = self.function(data.telescope, Some(data.result), data.body, next)?;
                let reaches = inner.reaches || data.unfold == Unfold::Opaque;
                Ok(Info {
                    form: !stateless,
                    reaches,
                    ..inner
                })
            }
            Term::App(fun, args) => self.app(term, fun, args, next),
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                let ty = eval_at(self.cx, self.locals.env(), data.ty, next)?;
                let class = class_at(self.cx, &self.locals, data.written, &ty)?;
                // A binding held `tracked` holds no value of the program, but
                // its value may still run what the program runs, a `match`
                // statement whose branches call actions: what it reaches,
                // and the closed computations in it, are read (`lang.md`
                // 2.15). An erased value runs nothing.
                let value_info = match class {
                    Class::Zero => Info::leaf(true),
                    Class::Tracked => {
                        let ran = self.visit(data.value, next)?;
                        let reaches = ran.reaches;
                        let found = self.finish(data.value, ran)?;
                        Info {
                            reaches,
                            found,
                            ..Info::leaf(true)
                        }
                    }
                    Class::One | Class::Many => self.visit(data.value, next)?,
                };
                let len = self.locals.len();
                let depth = self.depth();
                // The binding comes into scope as typing brings it
                // (`lang.md` 2.7): a call that is no term gives a new value,
                // so its name is a variable from here on, and any other
                // name is its value.
                let new = binds_a_new_value(self.cx, &self.locals, data.value, next)?;
                if new {
                    let level = self.locals.push_bound(ty);
                    if class.in_program() {
                        self.cx.hold_in_program(level);
                    }
                } else {
                    let value = eval_at(self.cx, self.locals.env(), data.value, next)?;
                    self.locals.push_defined(ty, value);
                }
                // A name bound to a value that mentions a runtime variable is
                // one too (`lang.md` 2.7 and 2.15), and so is the name of a
                // new value: it is not closed. One bound to a value nothing
                // could compute has no value the checker knows.
                self.push_flags(
                    (new || !value_info.closed()) && class.in_program(),
                    value_info.ghostly,
                    value_info.reaches,
                );
                // The body gives its own computations where it stands, under
                // the binding, so that its type is read with the binding in
                // scope and a mention of the name counts where it is.
                let mut body_type = None;
                let body = self.visit(data.body, next).and_then(|info| {
                    self.read = None;
                    let found = self.finish(data.body, info.clone())?;
                    body_type = self.read.take();
                    Ok(Info { found, ..info })
                });
                self.truncate(len);
                self.cx.leave_program(self.locals.depth());
                let body_info = body?.leave(depth);
                let mut parts = Vec::new();
                if class.in_program() {
                    let found = self.finish(data.value, value_info.clone())?;
                    parts.push((
                        data.value,
                        Info {
                            found,
                            ..value_info
                        },
                    ));
                }
                if class == Class::Tracked {
                    parts.push((data.value, value_info));
                }
                parts.push((data.body, body_info));
                // The type of the binding is the type its body has under
                // it, which was read there.
                self.typed = body_type.map(|ty| Typed {
                    term,
                    len: self.locals.len(),
                    defs: self.cx.innermost_def(),
                    ty,
                });
                Ok(Walk::combine_finished(parts, true, false))
            }
            Term::Tuple(ty, fields) => {
                let ty = eval_at(self.cx, self.locals.env(), ty, next)?;
                let terms = self.cx.store().terms(fields).to_vec();
                let values = terms
                    .iter()
                    .map(|field| eval_at(self.cx, self.locals.env(), *field, next))
                    .collect::<Result<Vec<_>, _>>()?;
                let Value::TupleTy(closure, _) = force_at(self.cx, ty, next)? else {
                    return Err(CoreError::Malformed);
                };
                let opened = open_telescope(self.cx, &closure, &values, next)?;
                let mut parts = Vec::new();
                for (binder, field) in opened.iter().zip(terms) {
                    if !class_at(self.cx, &self.locals, binder.written, &binder.ty)?.in_program() {
                        continue;
                    }
                    let info = self.visit(field, next)?;
                    parts.push((field, info));
                }
                self.combine(parts, true)
            }
            Term::Proj(base, _, _) => {
                let info = self.visit(base, next)?;
                // A field of a path is a path (`lang.md` 2.15).
                let form = info.form;
                self.combine(vec![(base, info)], form)
            }
            Term::Match(id) => self.matching(id, next),
        }
    }

    /// The body of a function or a loop: a runtime position of its own, under
    /// its binders, each a runtime variable unless it is a key or erased.
    fn function(
        &mut self,
        telescope: lus_term::ids::TelescopeId,
        fix_result: Option<TermId>,
        body: TermId,
        rec: u32,
    ) -> Result<Info, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let len = self.locals.len();
        let depth = self.depth();
        let before = *self.locals.env();
        let outcome = (|| {
            for binder in &binders {
                let ty = eval_at(self.cx, self.locals.env(), binder.ty, rec)?;
                let class = class_at(self.cx, &self.locals, binder.written, &ty)?;
                self.push_bound(ty, !binder.key && class.in_program());
                if !binder.key
                    && !class.in_program()
                    && let Some(last) = self.ghost.last_mut()
                {
                    *last = true;
                }
            }
            if let Some(result) = fix_result {
                // The body of a local function stands under the function
                // itself. A call of it is a jump back or a recursion, never
                // a value to compute apart, so it counts as what runs.
                let ty = Value::Pi(
                    crate::value::Closure {
                        env: before,
                        telescope,
                        body: result,
                    },
                    lus_term::term::PiClass::Computed,
                );
                self.push_bound(ty, true);
            }
            let info = self.visit(body, rec)?;
            let found = self.finish(body, info.clone())?;
            Ok(Info { found, ..info })
        })();
        self.truncate(len);
        Ok(outcome?.leave(depth))
    }

    fn app(
        &mut self,
        term: TermId,
        fun: TermId,
        args: lus_term::term::Range<TermId>,
        rec: u32,
    ) -> Result<Info, CoreError> {
        // A float literal and a vector literal are value forms (`lang.md`
        // 2.11, 2.15).
        if crate::float::is_literal_term(self.cx, term)
            || crate::simd::is_literal_term(self.cx, term)
        {
            return Ok(Info::leaf(true));
        }
        let terms = self.cx.store().terms(args).to_vec();
        let node = self.cx.store().term(fun).ok_or(CoreError::BadId)?;
        if let Term::TypeCon(..) = node {
            return Ok(Info::leaf(true));
        }
        let head_ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let values = terms
            .iter()
            .map(|arg| eval_at(self.cx, self.locals.env(), *arg, rec))
            .collect::<Result<Vec<_>, _>>()?;
        let classes = match callee_binders_at(self.cx, &self.locals, &head_ty, &values, rec) {
            Ok(classes) => classes,
            // A callee whose binders cannot be read here is left alone.
            Err(CoreError::Malformed) => {
                return Ok(Info {
                    reaches: true,
                    ..Info::leaf(false)
                });
            }
            Err(other) => return Err(other),
        };
        // A constructor's parameters are erased, and its type takes them
        // before its fields; `callee_binders` counts the type's parameters as
        // binders of the constructor's type, so the classes line up.
        let is_ctor = matches!(node, Term::Ctor(..));
        let result_zero = self.result_is_zero(&head_ty, &values, rec)?;
        let mut parts = Vec::new();
        if !is_ctor {
            let info = self.visit(fun, rec)?;
            parts.push((fun, info));
        }
        for (arg, class) in terms.iter().zip(classes) {
            if !class.in_program() {
                continue;
            }
            let info = self.visit(*arg, rec)?;
            parts.push((*arg, info));
        }
        // A call whose value is erased never runs, whatever it reads. One
        // whose value is a token runs when its callee is an action: `puts`
        // gives the `Host` back and writes a line (rule 6 of `lang.md` 1.3).
        let runs_for_tokens = match node {
            Term::Global(id, ..) => self.cx.signature().is_action(id),
            _ => false,
        };
        if result_zero && !runs_for_tokens {
            return Ok(Info::leaf(true));
        }
        // A call through a value whose type acts is no term, whatever its
        // head: it never reduces and runs as written (rule 6 of `lang.md`
        // 1.3, and 2.15).
        let acts = !is_ctor && !matches!(node, Term::Global(..)) && {
            let callee = eval_at(self.cx, self.locals.env(), fun, rec)?;
            let named = crate::eval::callee_global(self.cx, callee, rec)?;
            let locals = &self.locals;
            let types = |level: lus_term::ids::Lvl| locals.ty(level).cloned();
            named.is_some_and(|id| self.cx.signature().is_action(id))
                || super::action::acts_by_type(self.cx, locals.depth(), &types, &head_ty)?
        };
        let combined = self.combine(parts, is_ctor)?;
        Ok(Info {
            reaches: combined.reaches || acts,
            ..combined
        })
    }

    /// True when the result of the call is a type or of class `ghost`.
    fn result_is_zero(
        &mut self,
        head_ty: &Value<'r>,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<bool, CoreError> {
        let Value::Pi(closure, _) = force_at(self.cx, *head_ty, rec)? else {
            return Ok(false);
        };
        let result = crate::eval::close_body(self.cx, &closure, args, rec)?;
        Ok(!class_at(self.cx, &self.locals, Written::None, &result)?.in_program())
    }

    fn matching(&mut self, id: lus_term::ids::MatchId, rec: u32) -> Result<Info, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        if data.branches.is_empty() && data.default.is_none() {
            // A `match` with no branch is code that is never reached: it has
            // nothing to compute (`lang.md` 2.6).
            return Ok(Info::leaf(true));
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, data.scrutinee, rec)?;
        let erased = !class_at(self.cx, &self.locals, Written::None, &ty)?.in_program();
        let scrutinee = if erased {
            Info::leaf(true)
        } else {
            self.visit(data.scrutinee, rec)?
        };
        // A pattern on a closed value binds closed names; one on an erased
        // value knows nothing of it, so what it binds is no constant.
        let bound_runtime = erased || scrutinee.ghostly || !scrutinee.closed();
        let mut parts = Vec::new();
        if !erased {
            let found = self.finish(data.scrutinee, scrutinee.clone())?;
            parts.push((data.scrutinee, Info { found, ..scrutinee }));
        }
        let branches = self.cx.store().branches(data.branches).to_vec();
        let depth = self.depth();
        for branch in branches {
            let len = self.locals.len();
            let entered =
                enter_branch_at(self.cx, self.levels, &mut self.locals, data, branch, rec)?;
            // The fields and the hypotheses came into `locals`; their flags
            // follow. A hypothesis is erased, of class `Zero` (`lang.md` 2.6).
            // A field of a value nothing could compute has no value the
            // checker knows either.
            for (_, class) in &entered.fields {
                self.push_flags(
                    bound_runtime && class.in_program(),
                    !class.in_program(),
                    scrutinee.reaches,
                );
            }
            for _ in &entered.hypotheses {
                self.push_flags(false, true, false);
            }
            // The body gives its own computations under its fields, so that
            // its type is read where the fields are in scope.
            let body = self.visit(branch.body, rec).and_then(|info| {
                let found = self.finish(branch.body, info.clone())?;
                Ok(Info { found, ..info })
            });
            leave_branch(self.cx, &mut self.locals, entered);
            self.truncate(len);
            parts.push((branch.body, body?.leave(depth)));
        }
        if let Some(default) = data.default {
            let info = self.visit(default, rec)?;
            let found = self.finish(default, info.clone())?;
            parts.push((default, Info { found, ..info }));
        }
        // A `match` on an erased value where the program runs reads a ghost:
        // the error of usage, and nothing the checker computes. The step of
        // a measure, which takes its `Accessible` apart, reads nothing: a loop
        // that ends by its measure is closed as one that ends by its type
        // (`lang.md` 2.14, 2.15).
        let measure = erased && self.is_accessible(&ty, rec)?;
        Ok(Walk::combine_finished(parts, false, erased && !measure))
    }

    /// Whether `ty` is `Accessible` of the prelude, the type of a measure.
    fn is_accessible(&self, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        let accessible = self
            .cx
            .signature()
            .builtins()
            .type_con(lus_term::library::Known::PreludeAccessible);
        Ok(match force_at(self.cx, *ty, rec)? {
            Value::TypeCon(id, _, _) => Some(id) == accessible,
            _ => false,
        })
    }

    /// A node that binds names, a `match` or a binding: like
    /// [`Walk::combine`], but each part already gave its own computations
    /// where it stands, under what it binds. `form` says whether the node is a
    /// value form when its parts are, and `ghostly` whether it reads a ghost
    /// of its own.
    fn combine_finished(parts: Vec<(TermId, Info)>, form: bool, ghostly: bool) -> Info {
        let free = parts.iter().filter_map(|(_, info)| info.free).min();
        let reaches = parts.iter().any(|(_, info)| info.reaches);
        let mut info = Info {
            free,
            form: form && parts.iter().all(|(_, info)| info.form),
            reaches,
            ghostly: ghostly || parts.iter().any(|(_, info)| info.ghostly),
            found: Vec::new(),
        };
        if info.closed() && !info.reaches && !info.ghostly && !info.form {
            return info;
        }
        for (_, part) in parts {
            info.found.extend(part.found);
        }
        info
    }
}
