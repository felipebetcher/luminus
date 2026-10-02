//! The content discipline (`lang.md` 2.10): what the twin of a cell holds
//! after each operation on it, and what a read and a write ask of it.
//!
//! Every operation on a cell binds the twin again, by an erased binding
//! right after the statement that runs it. The kernel checks that binding
//! against the operation: a write leaves `.Init(e)`, the array with that cell
//! replaced, or the record with that field replaced; a read of a linear
//! content leaves `.Uninit`; a block, a `match` or a loop leaves the twin its
//! tuple carries out of it. A twin bound to anything else is refused, and so
//! is an operation whose twin is not bound again before the next statement
//! runs. A read needs the content full, a write to a linear cell needs it
//! empty, and a write to a field needs the record full. What stands in an
//! erased position reads and moves nothing.
//!
//! A block, a `match` or a loop that leaves a cell from outside it with
//! another twin hands the change out, and a twin bound to what it hands out
//! is decided at each of its exits. A loop's next turn finds each cell from
//! outside as the loop found it, unless a state carries its twin; a state of
//! type `T`, not `Content(T)`, carries a full cell by its value. A twin
//! given to a callee is the content of its cell in the caller. After a call
//! with a writer the twin of the cell it lent is the callee's out twin, and
//! what the result says of that out twin is all the caller knows of it. At
//! every exit of a function or a lambda the out twin it gives is the last
//! twin of the writer's cell; a writer whose result gives no out twin, and
//! the cell behind each pointer given back, in a field or in a record,
//! whose content the result does not state, are full.
//!
//! A cell dies at the `}` of its block with its content `.Uninit` or of
//! class `*`, and only a copyable content is let go with no operation. A
//! `Ptr(T, stack)` never leaves its frame (`lang.md` 4.2): it is not
//! returned, stored, made a loop state or passed to a tail call.

use std::rc::Rc;

use lus_core::ids::{Class, FixId, GlobalId, LetId, Lvl, MatchId, Origin, PlaceId, TermId};
use lus_core::term::{BranchData, FixKind, Place, Term, Written};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{binder_type, binders, enter, eval, eval_place, eval_place_node, leave, whnf};
use crate::typing::{Closedness, Context, Local, binding_scale, type_of};
use crate::value::{Closure, Elim, Env, MemoryHead, PlaceValue, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, cells};

/// Checks the content discipline in the body of the global `id`, one of the
/// globals of `cycle`, the cycle of forward declarations it is in. A
/// definition that is erased runs nothing and changes no cell.
pub fn check_contents(
    kernel: &mut Kernel,
    id: GlobalId,
    cycle: &[GlobalId],
) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_body(kernel, id, cycle);
    kernel.cache.clear();
    checked
}

fn check_body(kernel: &mut Kernel, id: GlobalId, cycle: &[GlobalId]) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(body) = decl.body else {
        return Ok(());
    };
    // An erased definition and a tracked function run nothing, so no cell is
    // read or written in them (`lang.md` 1.2).
    let runs = matches!(
        kernel.info.erased.get(id.index() as usize),
        Some(lus_core::check::Kind::Runs) | None
    );
    if !runs || kernel.signature.is_ghost(id) {
        return Ok(());
    }
    let mut walk = Walk {
        kernel,
        statements: Vec::new(),
        cycle: cycle.to_vec(),
        statement: None,
        body_result: None,
        waiting: Vec::new(),
        loops: Vec::new(),
        settled: Vec::new(),
    };
    if let Some(Term::Pi(_, result, _)) = walk.kernel.store.term(decl.ty) {
        walk.body_result = Some((body, result));
    }
    let at = walk.origin(body);
    let ty = eval(walk.kernel, &Env::new(), decl.ty)?;
    walk.returns_no_stack(&ty, at)?;
    walk.go(&Context::new(), body)?;
    // A cell moved out whole whose `}` did not follow: its twin says it is
    // still full where it is read next.
    if !walk.waiting.is_empty() {
        return Err(walk.refuse(at, Why::Twin));
    }
    Ok(())
}

/// An operation a statement runs on a cell, and the twin it prescribes after
/// it.
#[derive(Clone, Debug)]
enum Op {
    /// A write of that value into the cell.
    Write(PlaceValue, Value),
    /// A read that moves the content out: the content is linear.
    Move(PlaceValue),
    /// A call that is given a writer of the cell. What the callee leaves
    /// there is its out twin: field `field` of the result of the statement
    /// bound at `level`, when the call is that statement's whole value and
    /// its type has an out twin for the writer (`lang.md` 4.6).
    Out(PlaceValue, Option<(Lvl, u32)>),
    /// A block, a `match` or a loop that left the cell with another twin at
    /// one of its exits than the one it found: the twin at each exit, with
    /// the depth there. The twin bound after it is the one the statement
    /// hands out (`lang.md` 2.7, 2.10).
    Handed(PlaceValue, Vec<(Lvl, Option<Value>)>),
}

/// An operation run by a statement, and whether its twin must be bound
/// again. A cell no twin in scope covers may be given its first twin after
/// the operation, and need not be.
#[derive(Clone, Debug)]
struct Owed {
    op: Op,
    required: bool,
}

impl Op {
    /// The place of the twin this operation binds again: the cell itself, the
    /// array a cell of it lies in, or the record a field of it lies in.
    fn key(&self) -> PlaceValue {
        match self {
            Op::Out(place, _) | Op::Handed(place, _) => place.clone(),
            Op::Write(place, _) | Op::Move(place) => match place {
                PlaceValue::Index(array, _) => (**array).clone(),
                PlaceValue::Proj(record, _) if matches!(self, Op::Write(..)) => (**record).clone(),
                _ => place.clone(),
            },
        }
    }
}

/// The places a term ends at, each with the context there: the value of a
/// block after its last statement, or of each branch of a `match`.
type Tails = Vec<(Context, TermId)>;

/// A statement whose value hands twins out through a tuple: the context
/// before it, its value, and the level of its binder.
struct Statement {
    cx: Context,
    value: TermId,
    level: Lvl,
}

struct Walk<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    statements: Vec<Statement>,
    /// The globals of the cycle of forward declarations the global checked is
    /// in: a call of one of them in tail position is a jump that reuses the
    /// frame (`lang.md` 5).
    cycle: Vec<GlobalId>,
    /// The value of the statement whose operations are being read, and the
    /// level its binder takes: a call that is that whole value hands its
    /// out twins to the twins bound after it.
    statement: Option<(TermId, Lvl)>,
    /// The body of the global checked, when it is a function, and the
    /// result type its type gives it: its exits hand back its out twins.
    body_result: Option<(TermId, TermId)>,
    /// The local cells moved out whole by the statement before the value a
    /// block ends with, each with that value: the `}` that ends the cell
    /// there takes them (`lang.md` 2.10).
    waiting: Vec<(TermId, Lvl)>,
    /// The loops the walk is in, the outermost first: a call of one's name
    /// is its next turn.
    loops: Vec<Looping>,
    /// The twins bound to what a block, a `match` or a loop hands out, with
    /// what every exit decided of the content there.
    settled: Vec<Settled>,
}

/// What each exit of a statement decided of a content it hands out: full
/// at every exit, or empty at every exit (`lang.md` 2.7, 2.10). The twin is
/// the one bound at `level` to `twin`; the value is kept, so no other value
/// is ever taken for it.
#[derive(Clone)]
struct Settled {
    level: Lvl,
    twin: Option<Value>,
    full: bool,
    empty: bool,
}

/// A loop the walk is in: the level of its name, the context it was
/// entered from, and the places of the twins its state carries.
#[derive(Clone)]
struct Looping {
    itself: Lvl,
    entry: Context,
    carried: Vec<PlaceValue>,
}

impl Walk<'_, '_> {
    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    /// Walks a term with no statement before it whose twins are owed, and
    /// gives the places it ends at. The term is the value a block or a
    /// function ends with, so what it runs on cells at its surface is
    /// checked here: no statement after it reads it.
    fn go(&mut self, cx: &Context, term: TermId) -> Result<Tails, Refusal> {
        self.go_at(cx, term, true)
    }

    /// Walks a part of a term whose operations the caller checks: only its
    /// blocks, branches, loops and functions are walked.
    fn go_part(&mut self, cx: &Context, term: TermId) -> Result<Tails, Refusal> {
        self.go_at(cx, term, false)
    }

    fn go_at(&mut self, cx: &Context, term: TermId, surface: bool) -> Result<Tails, Refusal> {
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let done = self.go_term(cx, term, &mut Vec::new(), surface);
        leave(self.kernel);
        done
    }

    fn go_term(
        &mut self,
        cx: &Context,
        term: TermId,
        owed: &mut Vec<Owed>,
        surface: bool,
    ) -> Result<Tails, Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        match node {
            Term::Let(id) => return self.go_let(cx, id, owed, at),
            _ => self.no_owed_at_end(cx, owed, term, at)?,
        }
        if surface && !matches!(node, Term::Lam(..) | Term::Fix(_)) {
            // The value a block ends with reads and writes cells as a
            // statement does; what it leaves is handed out, not bound again.
            let before = self.statement.take();
            let checked = self.operations(cx, term, &mut Vec::new());
            self.statement = before;
            checked?;
        }
        let here = vec![(cx.clone(), term)];
        match node {
            Term::Lam(telescope, body) => {
                let (inner, cells) = self.open(cx, telescope, at)?;
                let tails = self.go(&inner, body)?;
                self.at_the_end(&cells, &tails, None)?;
                self.tail_calls(&tails, None)?;
                match self.body_result {
                    Some((lam, result)) if lam == term => {
                        self.writers_out(cx, &inner, result, &tails, at)?;
                        self.exits_full(cx.depth(), &inner, result, &tails)?;
                    }
                    // A lambda's result is the type of what each exit gives.
                    _ => self.lambda_exits(cx.depth(), &inner, &tails)?,
                }
                Ok(here)
            }
            Term::Fix(id) => {
                self.go_fix(cx, id, at)?;
                Ok(here)
            }
            Term::Match(id) => self.go_match(cx, id, at),
            Term::App(head, args) => {
                self.go_part(cx, head)?;
                let args = store.terms(args).to_vec();
                for (arg, runs) in args.iter().zip(self.args_run(cx, head, &args, at)?) {
                    if runs {
                        self.go_part(cx, *arg)?;
                    }
                }
                Ok(here)
            }
            Term::Tuple(ty, fields) => {
                let fields = store.terms(fields).to_vec();
                for (field, runs) in fields.iter().zip(self.fields_run(cx, ty, &fields, at)?) {
                    if runs {
                        self.go_part(cx, *field)?;
                    }
                }
                Ok(here)
            }
            Term::List(_, fields) => {
                for field in store.terms(fields).to_vec() {
                    self.go_part(cx, field)?;
                }
                Ok(here)
            }
            Term::Proj(inner, field, _) => {
                if self.field_runs(cx, term, inner, field)? {
                    self.go_part(cx, inner)?;
                }
                Ok(here)
            }
            Term::Write(_, value) | Term::Repeat(_, value, _) => {
                self.go_part(cx, value)?;
                Ok(here)
            }
            _ => Ok(here),
        }
    }

    /// An operation whose twin was not bound again before the next statement
    /// runs, or before the block ends, left its cell with a twin that says
    /// what it held before (`lang.md` 2.10).
    fn no_owed(&self, owed: &[Owed], at: Origin) -> Result<(), Refusal> {
        if owed.iter().all(|owed| !owed.required) {
            Ok(())
        } else {
            Err(self.refuse(at, Why::Twin))
        }
    }

    /// What the statement before the value a block ends with owes. A whole
    /// cell it moved out may wait for the `}` that ends the cell: it dies
    /// empty there (`lang.md` 2.10). Any other debt is refused as
    /// [`Walk::no_owed`] refuses it.
    fn no_owed_at_end(
        &mut self,
        cx: &Context,
        owed: &[Owed],
        tail: TermId,
        at: Origin,
    ) -> Result<(), Refusal> {
        let mut waiting = Vec::new();
        for owed in owed.iter().filter(|owed| owed.required) {
            match &owed.op {
                Op::Move(PlaceValue::Cell(lvl)) => waiting.push((tail, *lvl)),
                _ => return Err(self.refuse(at, Why::Twin)),
            }
        }
        for &(_, lvl) in &waiting {
            // The value it ends with finds the cell moved out.
            if self.uses(cx, tail, lvl)? {
                return Err(self.refuse(at, Why::Twin));
            }
        }
        self.waiting.extend(waiting);
        Ok(())
    }

    fn go_let(
        &mut self,
        cx: &Context,
        id: LetId,
        owed: &mut Vec<Owed>,
        at: Origin,
    ) -> Result<Tails, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.let_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = eval(self.kernel, cx.env(), data.ty)?;
        let runs = binding_scale(self.kernel, cx, data.written, &ty, data.value)?;
        if let Some(place) = data.twin_of {
            self.check_twin(cx, place, &ty, data.value, owed, at)?;
        } else if runs != Class::Zero {
            self.no_owed(owed, at)?;
            // The statement's own blocks, branches and loops come first, then
            // what it runs on cells at its surface, in order.
            self.go_part(cx, data.value)?;
            let mut ops = Vec::new();
            let before = self.statement.replace((data.value, cx.depth()));
            let found = self.operations(cx, data.value, &mut ops);
            self.statement = before;
            found?;
            if hands_out(store, data.value) {
                ops.extend(self.handed(cx, data.value)?);
            }
            *owed = ops;
            if hands_out(store, data.value) {
                self.statements.push(Statement {
                    cx: cx.clone(),
                    value: data.value,
                    level: cx.depth(),
                });
            }
        }
        // A binding of class `0` does not run: its value stands in an erased
        // position, where a cell is its content and nothing is read or moved
        // (`lang.md` 1.3, 2.10).
        let value = eval(self.kernel, cx.env(), data.value)?;
        // A twin just decided at each exit of the statement before is this
        // value from here on.
        if data.twin_of.is_some()
            && let Some(settled) = self.settled.last_mut()
            && settled.level == cx.depth()
            && settled.twin.is_none()
        {
            settled.twin = Some(value.clone());
        }
        let local = Local {
            ty,
            definition: Some(value),
        };
        let inner = cells::push_binder(
            self.kernel,
            cx,
            local,
            Closedness::As(data.value, cx.depth()),
            data.twin_of,
            at,
        )?;
        let body_at = self.origin(data.body);
        enter(self.kernel, body_at)?;
        let done = self.go_term(&inner, data.body, owed, true);
        leave(self.kernel);
        let level = cx.depth();
        self.statements.retain(|statement| statement.level < level);
        let tails = done?;
        // The cell of a binding that runs dies at the `}` of its block.
        if runs != Class::Zero && data.twin_of.is_none() {
            self.at_the_end(&[level], &tails, None)?;
        }
        Ok(tails)
    }

    // ---- what a statement runs ---------------------------------------------------

    /// The operations on cells a statement runs at its surface, in the order
    /// they run, each checked against the content it finds. What its blocks,
    /// branches and loops run is theirs.
    fn operations(
        &mut self,
        cx: &Context,
        term: TermId,
        ops: &mut Vec<Owed>,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        match node {
            Term::App(head, args) => {
                self.operations(cx, head, ops)?;
                let args = store.terms(args).to_vec();
                for (arg, runs) in args.iter().zip(self.args_run(cx, head, &args, at)?) {
                    if runs {
                        self.operations(cx, *arg, ops)?;
                    }
                }
                self.twins_given_to_call(cx, head, &args, ops, at)?;
                // Each writer the call is given changes its cell: the twin
                // bound after the statement is the callee's out twin.
                let whole = self.statement.filter(|(value, _)| *value == term);
                for (place, field) in self.writers(cx, head, &args, at)? {
                    let given = match (whole, field) {
                        (Some((_, level)), Some(field)) => Some((level, field)),
                        _ => None,
                    };
                    owe(cx, ops, Op::Out(place, given));
                }
            }
            Term::Var(ix) => {
                // A variable whose cell has a twin is read out of its cell,
                // as a read of the whole cell is.
                if let Some(lvl) = cx.depth().0.checked_sub(ix.0 + 1).map(Lvl) {
                    let place = PlaceValue::Cell(lvl);
                    if cx.env().twin(&place).is_some() {
                        let held = type_of(self.kernel, cx, term)?;
                        self.read_at(cx, place, &held, ops, at)?;
                    }
                }
            }
            Term::Tuple(ty, fields) => {
                let fields = store.terms(fields).to_vec();
                for (field, runs) in fields.iter().zip(self.fields_run(cx, ty, &fields, at)?) {
                    if runs {
                        self.operations(cx, *field, ops)?;
                    }
                }
                let tuple = eval(self.kernel, cx.env(), ty)?;
                let tuple = whnf(self.kernel, &tuple)?;
                if let ValueKind::TupleTy(telescope, _) = tuple.kind() {
                    let telescope = telescope.clone();
                    self.twins_given(cx, &telescope, &fields, ops, at)?;
                }
            }
            Term::List(_, fields) => {
                for field in store.terms(fields).to_vec() {
                    self.operations(cx, field, ops)?;
                }
            }
            Term::Proj(inner, field, _) => {
                if self.field_runs(cx, term, inner, field)? {
                    self.operations(cx, inner, ops)?;
                }
            }
            Term::Repeat(_, value, _) => self.operations(cx, value, ops)?,
            Term::Match(id) => {
                if let Some(data) = store.match_data(id) {
                    self.operations(cx, data.scrutinee, ops)?;
                }
            }
            Term::Read(cell) => self.read(cx, cell, ops, at)?,
            Term::Write(cell, value) => {
                self.operations(cx, value, ops)?;
                self.write(cx, cell, value, ops, at)?;
            }
            _ => {}
        }
        Ok(())
    }

    // ---- twins given to a binder --------------------------------------------------

    /// The twins a call gives its callee: a twin binder of a function, of a
    /// loop or of a constructor's field takes the content of its cell in the
    /// caller, and nothing else. A parameter's cell is full on entry, and a
    /// loop's carried twin is what the cell holds at each turn, only when
    /// that holds (`lang.md` 2.10, 2.14).
    fn twins_given_to_call(
        &mut self,
        cx: &Context,
        head: TermId,
        args: &[TermId],
        ops: &[Owed],
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        match store.term(head) {
            Some(Term::TypeCon(_) | Term::Decided(_)) => Ok(()),
            Some(Term::Ctor(id)) => {
                let signature = self.kernel.signature;
                let found = signature.ctor(id).and_then(|decl| {
                    let owner = signature.type_con(decl.type_con)?;
                    Some((store.telescope_len(owner.params) as usize, decl.fields))
                });
                let Some((params, fields)) = found else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let Some(given) = args.get(params..) else {
                    return Ok(());
                };
                let mut values = Vec::with_capacity(params);
                for &arg in args.iter().take(params) {
                    values.push(eval(self.kernel, cx.env(), arg)?);
                }
                let telescope = Telescope::of_term(Env::new().extend(&values), fields);
                self.twins_given(cx, &telescope, given, ops, at)
            }
            _ => {
                let ty = type_of(self.kernel, cx, head)?;
                let ty = whnf(self.kernel, &ty)?;
                let ValueKind::Pi(telescope, _, _) = ty.kind() else {
                    return Ok(());
                };
                let telescope = telescope.clone();
                self.twins_given(cx, &telescope, args, ops, at)
            }
        }
    }

    /// Each value given to a twin binder of `telescope` converts with the
    /// content of the cell the binder is the twin of, read in the caller.
    /// A cell that an operation of the same statement changed before is
    /// refused: the kernel does not follow its content there.
    fn twins_given(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        given: &[TermId],
        ops: &[Owed],
        at: Origin,
    ) -> Result<(), Refusal> {
        let list = binders(self.kernel, telescope, at)?;
        if list.len() != given.len() || list.iter().all(|binder| binder.twin_of.is_none()) {
            return Ok(());
        }
        let mut values = Vec::with_capacity(given.len());
        for (number, (binder, &arg)) in list.iter().zip(given).enumerate() {
            if let Some(place) = binder.twin_of
                && self.names_a_caller_cell(place, number, given)
            {
                let env = crate::eval::telescope_env(self.kernel, telescope, &values)?;
                let key = eval_place_node(self.kernel, &env, place, at)?;
                let key = cx.env().resolve(&key);
                if stale(&key, ops) {
                    return Err(self.refuse(at, Why::Twin));
                }
                let value = eval(self.kernel, cx.env(), arg)?;
                let ty = eval(self.kernel, &env, binder.ty)?;
                if !self.is_content_of(cx, &key, &ty, &value)? {
                    return Err(self.refuse(at, Why::Twin));
                }
            }
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        Ok(())
    }

    /// Whether the place of a twin binder, the binder at `number`, names a
    /// cell of the caller: a place of an earlier binder given a variable or
    /// a lend, a hidden place, or a cell the callee's own scope names. An
    /// earlier binder given any other value holds a value made by the call's
    /// arguments, whose cell has no twin in the caller.
    fn names_a_caller_cell(&self, place: Place, number: usize, given: &[TermId]) -> bool {
        let store = self.kernel.store;
        let mut at = place;
        loop {
            at = match at {
                Place::Val(inner) | Place::Proj(inner, _, _) | Place::Index(inner, _) => {
                    match store.place(inner) {
                        Some(next) => next,
                        None => return false,
                    }
                }
                Place::Cell(ix) => {
                    let Some(earlier) = number.checked_sub(ix.0 as usize + 1) else {
                        return true;
                    };
                    return matches!(
                        given.get(earlier).and_then(|&arg| store.term(arg)),
                        Some(Term::Var(_) | Term::Lend(..))
                    );
                }
                Place::Abstract(_) | Place::Term(_) | Place::Static => return true,
            };
        }
    }

    /// Whether `value` is the content of the cell at `key` in `cx`: its
    /// twin, a cell of its array's twin, or, with no twin in scope, the
    /// content no fact knows that an erased read of it gives. A twin binder
    /// of type `T`, not `Content(T)`, holds the value inside a full cell.
    fn is_content_of(
        &mut self,
        cx: &Context,
        key: &PlaceValue,
        ty: &Value,
        value: &Value,
    ) -> Result<bool, Refusal> {
        let by_value = self.content_elem(ty)?.is_none() && self.list_elem(ty)?.is_none();
        let depth = cx.depth();
        let mut candidates = Vec::new();
        if let Some(content) = self.content(cx, key, &[])? {
            candidates.push(content);
        } else if let PlaceValue::Val(_) = key {
            let head = match cx.env().waited_on(key) {
                Some(lvl) => MemoryHead::ValAt(key.clone(), Value::var(lvl)),
                None => MemoryHead::Val(key.clone()),
            };
            candidates.push(Value::new(ValueKind::Memory(head, Vec::new())));
        } else {
            // A cell of the caller with no twin, a local bound to its value:
            // nothing in scope says what it holds but that value.
            return Ok(true);
        }
        if let PlaceValue::Index(array, index) = key
            && let Some((level, twin)) = cx.env().twin_at(array)
            && let (Some(content_at), Some(elem)) = (
                self.kernel.signature.builtins().content_at,
                self.twin_elem(cx, level)?,
            )
        {
            for number in numbers_of(self.kernel.signature.builtins().nat_of_u64, index) {
                candidates.push(global(content_at, vec![elem.clone(), twin.clone(), number]));
            }
        }
        for candidate in candidates {
            if by_value {
                if let Some(held) = self.full_value(cx, &candidate)?
                    && conv(self.kernel, depth, &held, value)?
                {
                    return Ok(true);
                }
            } else if conv(self.kernel, depth, &candidate, value)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // ---- what runs ------------------------------------------------------------------

    /// Whether each argument of a call runs: a binder of class `0` takes an
    /// erased argument, which reads no cell and moves nothing (`lang.md` 1.3,
    /// rule 2). The arguments of a type former are erased.
    fn args_run(
        &mut self,
        cx: &Context,
        head: TermId,
        args: &[TermId],
        at: Origin,
    ) -> Result<Vec<bool>, Refusal> {
        let store = self.kernel.store;
        match store.term(head) {
            Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(vec![false; args.len()]),
            Some(Term::Ctor(id)) => return self.ctor_args_run(cx, id, args, at),
            _ => {}
        }
        let ty = type_of(self.kernel, cx, head)?;
        let ty = whnf(self.kernel, &ty)?;
        let ValueKind::Pi(telescope, _, _) = ty.kind() else {
            return Ok(vec![true; args.len()]);
        };
        self.binders_run(cx, telescope, args, at)
    }

    /// Whether each field of a tuple runs, by the binders of its type.
    fn fields_run(
        &mut self,
        cx: &Context,
        ty: TermId,
        fields: &[TermId],
        at: Origin,
    ) -> Result<Vec<bool>, Refusal> {
        let ty = eval(self.kernel, cx.env(), ty)?;
        let ty = whnf(self.kernel, &ty)?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(vec![true; fields.len()]);
        };
        self.binders_run(cx, telescope, fields, at)
    }

    /// Whether each value given for the binders of a telescope runs: each
    /// binder's type is taken under the values before it.
    fn binders_run(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        given: &[TermId],
        at: Origin,
    ) -> Result<Vec<bool>, Refusal> {
        let list = binders(self.kernel, telescope, at)?;
        if list.len() != given.len() {
            return Ok(vec![true; given.len()]);
        }
        let mut values = Vec::with_capacity(given.len());
        let mut runs = Vec::with_capacity(given.len());
        for (binder, &value) in list.iter().zip(given) {
            let ty = binder_type(self.kernel, telescope, binder, &values)?;
            runs.push(class::counting(self.kernel, cx, binder.written, &ty)? != Class::Zero);
            values.push(eval(self.kernel, cx.env(), value)?);
        }
        Ok(runs)
    }

    /// Whether each argument of a constructor runs: the parameters of its
    /// type are erased, and each field counts at its binder (`lang.md` 2.4).
    fn ctor_args_run(
        &mut self,
        cx: &Context,
        id: lus_core::ids::CtorId,
        args: &[TermId],
        at: Origin,
    ) -> Result<Vec<bool>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let found = signature.ctor(id).and_then(|decl| {
            let owner = signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.params)?.len();
            let fields = store.telescope(decl.fields)?.to_vec();
            Some((params, fields))
        });
        let Some((params, fields)) = found else {
            return Err(self.refuse(at, Why::Malformed));
        };
        if args.len() != params + fields.len() {
            return Ok(vec![true; args.len()]);
        }
        let mut runs = vec![false; params];
        let mut values = Vec::with_capacity(args.len());
        for &arg in args.iter().take(params) {
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        for (binder, &arg) in fields.iter().zip(args.iter().skip(params)) {
            let ty = eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
            let running = class::counting(self.kernel, cx, binder.written, &ty)? != Class::Zero;
            if running {
                // A `Ptr(T, stack)` stored in a field would leave its frame
                // with the record (`lang.md` 4.2).
                self.stays(cx, &ty, at)?;
            }
            runs.push(running);
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        Ok(runs)
    }

    /// Whether a projection runs: a field of class `0` has no bits, so the
    /// projection reads nothing of the value it is taken of (`lang.md` 1.3).
    fn field_runs(
        &mut self,
        cx: &Context,
        term: TermId,
        inner: TermId,
        field: u32,
    ) -> Result<bool, Refusal> {
        let ty = type_of(self.kernel, cx, term)?;
        if class::class_of(self.kernel, cx, &ty)? == Class4::Zero {
            return Ok(false);
        }
        let whole = type_of(self.kernel, cx, inner)?;
        let whole = whnf(self.kernel, &whole)?;
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let written = match whole.kind() {
            ValueKind::TupleTy(telescope, _) => {
                let at = self.origin(term);
                binders(self.kernel, telescope, at)?
                    .get(field as usize)
                    .map(|binder| binder.written)
            }
            ValueKind::TypeCon(type_con, _) => signature
                .type_con(*type_con)
                .and_then(|decl| match decl.ctors.as_slice() {
                    [only] => signature.ctor(*only),
                    _ => None,
                })
                .and_then(|decl| store.telescope(decl.fields))
                .and_then(|list| list.get(field as usize).map(|binder| binder.written)),
            _ => None,
        };
        Ok(written != Some(Written::Ghost))
    }

    /// The writers a call is given where they run: for each, the cell its
    /// type names in the caller, and the field of the call's result that is
    /// its out twin when the callee's type has one (`lang.md` 4.6).
    fn writers(
        &mut self,
        cx: &Context,
        head: TermId,
        args: &[TermId],
        at: Origin,
    ) -> Result<Vec<(PlaceValue, Option<u32>)>, Refusal> {
        let store = self.kernel.store;
        if matches!(
            store.term(head),
            Some(Term::TypeCon(_) | Term::Decided(_) | Term::Ctor(_))
        ) {
            return Ok(Vec::new());
        }
        let ty = type_of(self.kernel, cx, head)?;
        let ty = whnf(self.kernel, &ty)?;
        let ValueKind::Pi(telescope, result, _) = ty.kind() else {
            return Ok(Vec::new());
        };
        let (telescope, result) = (telescope.clone(), result.clone());
        let list = binders(self.kernel, &telescope, at)?;
        if list.len() != args.len() {
            return Ok(Vec::new());
        }
        let outs = match &result {
            Closure::Term { term, .. } => out_fields(store, *term, list.len()),
            Closure::Value { .. } => Vec::new(),
        };
        let mut values = Vec::with_capacity(args.len());
        let mut found = Vec::new();
        for (number, (binder, &arg)) in list.iter().zip(args).enumerate() {
            let ty = binder_type(self.kernel, &telescope, binder, &values)?;
            let runs = class::counting(self.kernel, cx, binder.written, &ty)? != Class::Zero;
            let ty = whnf(self.kernel, &ty)?;
            if runs && let ValueKind::Mut(_, named) = ty.kind() {
                let place = cx.env().resolve(named);
                let field = outs
                    .iter()
                    .find(|(param, _)| *param == number)
                    .map(|(_, field)| *field);
                found.push((place, field));
            }
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        Ok(found)
    }

    /// Each out twin of a function's result is what the body's last twin of
    /// the writer's cell holds at every exit: the field of the tuple the
    /// exit gives, or the out twin of a call the exit passes the writer on
    /// to (`lang.md` 4.6). `outer` is the context of the function, `opened`
    /// the context under its parameters.
    fn writers_out(
        &mut self,
        outer: &Context,
        opened: &Context,
        result: TermId,
        tails: &Tails,
        at: Origin,
    ) -> Result<(), Refusal> {
        let first = outer.depth().0;
        let count = opened.depth().0.saturating_sub(first) as usize;
        for (param, field) in out_fields(self.kernel.store, result, count) {
            let Some(number) = u32::try_from(param).ok().and_then(|p| first.checked_add(p)) else {
                return Err(self.refuse(at, Why::Limit));
            };
            let Some(ty) = opened.at_level(Lvl(number)).map(|local| local.ty.clone()) else {
                return Err(self.refuse(at, Why::Malformed));
            };
            let ty = whnf(self.kernel, &ty)?;
            // An out twin stands on a writer; any other the typing refuses.
            let ValueKind::Mut(_, named) = ty.kind() else {
                continue;
            };
            let key = opened.env().resolve(named);
            for (cx, tail) in tails {
                self.hands_back(cx, *tail, &key, field)?;
            }
        }
        Ok(())
    }

    /// What a function leaves its caller: at every exit, the cell a writer
    /// parameter lends holds a value, unless the result gives its out twin
    /// and so says what it holds, and so does the cell behind each
    /// pointer the result gives back that no field of the result states the
    /// content of, and behind each pointer those cells hold. Its caller
    /// reads them as full, as a function reads its parameters' cells on
    /// entry (`lang.md` 2.10, 4.6). A writer passed on to a call, and a
    /// result a call gives, are that callee's to keep full. `first` is the
    /// level of the first parameter, `opened` the context under them.
    fn exits_full(
        &mut self,
        first: Lvl,
        opened: &Context,
        result: TermId,
        tails: &Tails,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let mut exits: Tails = Vec::new();
        for (cx, tail) in tails {
            if matches!(store.term(*tail), Some(Term::App(..) | Term::Fix(_)))
                && hands_out(store, *tail)
            {
                self.leaves(cx, *tail, &mut Vec::new(), &mut exits)?;
            } else {
                exits.push((cx.clone(), *tail));
            }
        }
        // A writer whose out twin the result gives leaves what the result
        // says, as its typing checks; any other leaves its cell full.
        let count = opened.depth().0.saturating_sub(first.0) as usize;
        let outs = out_fields(store, result, count);
        let mut writers = Vec::new();
        for (param, level) in (first.0..opened.depth().0).enumerate() {
            if outs.iter().any(|(given, _)| *given == param) {
                continue;
            }
            let Some(ty) = opened.at_level(Lvl(level)).map(|local| local.ty.clone()) else {
                continue;
            };
            let ty = whnf(self.kernel, &ty)?;
            if let ValueKind::Mut(held, named) = ty.kind() {
                writers.push((opened.env().resolve(named), held.clone()));
            }
        }
        for (cx, tail) in exits {
            let at = self.origin(tail);
            let passed_on = match store.term(tail) {
                Some(Term::App(head, args)) => {
                    let args = store.terms(args).to_vec();
                    self.writers(&cx, head, &args, at)?
                }
                _ => Vec::new(),
            };
            for (key, held) in &writers {
                if passed_on.iter().any(|(place, _)| place.same_cell(key)) {
                    continue;
                }
                self.full_behind(&cx, key, held, FUEL, at)?;
            }
            self.result_full(&cx, tail, result, at)?;
        }
        Ok(())
    }

    /// What a lambda leaves its caller, as [`Walk::writers_out`] and
    /// [`Walk::exits_full`] check it of a function: its result is the type
    /// of what each exit gives, so the out twins and the facts are read off
    /// that type at each exit (`lang.md` 2.10, 4.5, 4.6). `first` is the
    /// level of the first parameter, `opened` the context under them.
    fn lambda_exits(&mut self, first: Lvl, opened: &Context, tails: &Tails) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let mut writers = Vec::new();
        for level in first.0..opened.depth().0 {
            let Some(ty) = opened.at_level(Lvl(level)).map(|local| local.ty.clone()) else {
                continue;
            };
            let ty = whnf(self.kernel, &ty)?;
            if let ValueKind::Mut(held, named) = ty.kind() {
                writers.push((opened.env().resolve(named), held.clone()));
            }
        }
        for (cx, tail) in tails {
            let at = self.origin(*tail);
            let ty = type_of(self.kernel, cx, *tail)?;
            let ty = whnf(self.kernel, &ty)?;
            let (outs, stated) = match ty.kind() {
                ValueKind::TupleTy(telescope, _)
                    if telescope.rest.is_none() && telescope.made.is_none() =>
                {
                    let telescope = telescope.clone();
                    let outs = self.twins_in(cx, &telescope, &writers, at)?;
                    (outs, stated_fields(store, telescope.id))
                }
                _ => (Vec::new(), Vec::new()),
            };
            let passed_on = match store.term(*tail) {
                Some(Term::App(head, args)) => {
                    let args = store.terms(args).to_vec();
                    self.writers(cx, head, &args, at)?
                }
                _ => Vec::new(),
            };
            for (number, (key, held)) in writers.iter().enumerate() {
                match outs.iter().find(|(writer, _)| *writer == number) {
                    Some(&(_, field)) => self.hands_back(cx, *tail, key, field)?,
                    None if passed_on.iter().any(|(place, _)| place.same_cell(key)) => {}
                    None => self.full_behind(cx, key, held, FUEL, at)?,
                }
            }
            self.result_full_stated(cx, *tail, &stated, at)?;
        }
        Ok(())
    }

    /// The fields of a tuple type that are twins of the cells `writers`
    /// lend: each writer's number and its field.
    fn twins_in(
        &mut self,
        cx: &Context,
        telescope: &Telescope,
        writers: &[(PlaceValue, Value)],
        at: Origin,
    ) -> Result<Vec<(usize, u32)>, Refusal> {
        let list = binders(self.kernel, telescope, at)?;
        let count = u32::try_from(list.len()).map_err(|_| self.refuse(at, Why::Limit))?;
        let first = crate::eval::placeholders(self.kernel, count, at)?;
        let mut earlier = Vec::with_capacity(list.len());
        let mut found = Vec::new();
        for (field, binder) in (0u32..).zip(&list) {
            if let Some(place) = binder.twin_of {
                let env = crate::eval::telescope_env(self.kernel, telescope, &earlier)?;
                let key = eval_place_node(self.kernel, &env, place, at)?;
                let key = cx.env().resolve(&env.resolve(&key));
                if let Some(number) = writers.iter().position(|(cell, _)| cell.same_cell(&key)) {
                    found.push((number, field));
                }
            }
            earlier.push(Value::var(Lvl(first.0.saturating_add(field))));
        }
        Ok(found)
    }

    /// The cells behind the pointers the value `tail` gives back hold values:
    /// a pointer that is a field of the result tuple whose content no later
    /// field states, or one held in a constructor the result is.
    fn result_full(
        &mut self,
        cx: &Context,
        tail: TermId,
        result: TermId,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let stated = match store.term(result) {
            Some(Term::TupleTy(fields, _)) => stated_fields(store, fields),
            _ => Vec::new(),
        };
        self.result_full_stated(cx, tail, &stated, at)
    }

    /// [`Walk::result_full`], with `stated` saying which fields of the
    /// result a later field states the content of.
    fn result_full_stated(
        &mut self,
        cx: &Context,
        tail: TermId,
        stated: &[bool],
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        match store.term(tail) {
            Some(Term::Tuple(ty, fields)) => {
                let fields = store.terms(fields).to_vec();
                let runs = self.fields_run(cx, ty, &fields, at)?;
                for (number, (field, runs)) in fields.iter().zip(runs).enumerate() {
                    if runs && !stated.get(number).copied().unwrap_or(false) {
                        self.given_full(cx, *field, at)?;
                    }
                }
                Ok(())
            }
            _ => self.given_full(cx, tail, at),
        }
    }

    /// The cell behind a pointer a value gives back holds a value: a
    /// variable that holds a pointer or a record with pointers in its
    /// fields, or the runtime fields of a constructor. A field whose content
    /// a later field states is what that field says.
    fn given_full(&mut self, cx: &Context, value: TermId, at: Origin) -> Result<(), Refusal> {
        let store = self.kernel.store;
        match store.term(value) {
            Some(Term::Var(ix)) => {
                let Some(lvl) = cx.depth().0.checked_sub(ix.0 + 1).map(Lvl) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = type_of(self.kernel, cx, value)?;
                let key = cx.env().resolve(&PlaceValue::Cell(lvl));
                self.pointers_full(cx, &key, &ty, FUEL, at)?;
                let held = eval(self.kernel, cx.env(), value)?;
                self.fields_full(cx, &held, &ty, FUEL, at)
            }
            Some(Term::App(head, args)) => {
                let Some(Term::Ctor(id)) = store.term(head) else {
                    return Ok(());
                };
                let signature = self.kernel.signature;
                let Some(decl) = signature.ctor(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let params = signature
                    .type_con(decl.type_con)
                    .map_or(0, |owner| store.telescope_len(owner.params) as usize);
                let stated = stated_fields(store, decl.fields);
                let args = store.terms(args).to_vec();
                let runs = self.args_run(cx, head, &args, at)?;
                for (number, (arg, runs)) in args.iter().zip(runs).enumerate() {
                    let said = number
                        .checked_sub(params)
                        .and_then(|field| stated.get(field).copied())
                        .unwrap_or(false);
                    if runs && !said {
                        self.given_full(cx, *arg, at)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// The cells behind the pointers in the runtime fields of a record, a
    /// value of type `ty`, hold values, unless a later field states their
    /// content; and so, down the records in those fields. A field of a
    /// value the kernel cannot take apart is the callee's that made it.
    fn fields_full(
        &mut self,
        cx: &Context,
        value: &Value,
        ty: &Value,
        fuel: u32,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(fuel) = fuel.checked_sub(1) else {
            return Ok(());
        };
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let ty = whnf(self.kernel, ty)?;
        let (telescope, stated) = match ty.kind() {
            ValueKind::TypeCon(id, args) => {
                let Some(decl) = signature.type_con(*id) else {
                    return Ok(());
                };
                let [only] = decl.ctors.as_slice() else {
                    return Ok(());
                };
                let Some(ctor) = signature.ctor(*only) else {
                    return Ok(());
                };
                let params = store.telescope_len(decl.params) as usize;
                let env = Env::new().extend(args.get(..params).unwrap_or(&[]));
                (
                    Telescope::of_term(env, ctor.fields),
                    stated_fields(store, ctor.fields),
                )
            }
            ValueKind::TupleTy(telescope, _)
                if telescope.rest.is_none() && telescope.made.is_none() =>
            {
                (telescope.clone(), stated_fields(store, telescope.id))
            }
            _ => return Ok(()),
        };
        let list = binders(self.kernel, &telescope, at)?;
        let value = whnf(self.kernel, value)?;
        let mut earlier = Vec::with_capacity(list.len());
        for (number, binder) in (0u32..).zip(&list) {
            let Some(field) = field_of(&value, number, list.len()) else {
                return Ok(());
            };
            let field_ty = binder_type(self.kernel, &telescope, binder, &earlier)?;
            let runs = class::counting(self.kernel, cx, binder.written, &field_ty)? != Class::Zero;
            let said = stated.get(number as usize).copied().unwrap_or(false);
            if runs && !said {
                if let Some(pointee) = self.pointee_of(&field_ty)?
                    && let Some(place) = place_of_value(&field)
                {
                    let behind = cx.env().resolve(&PlaceValue::Val(Rc::new(place)));
                    self.full_behind(cx, &behind, &pointee, fuel, at)?;
                }
                self.fields_full(cx, &field, &field_ty, fuel, at)?;
            }
            earlier.push(field);
        }
        Ok(())
    }

    /// The cell at `key`, which holds a `held`, holds a value, and so do the
    /// cells behind the pointers in it.
    fn full_behind(
        &mut self,
        cx: &Context,
        key: &PlaceValue,
        held: &Value,
        fuel: u32,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(fuel) = fuel.checked_sub(1) else {
            return Ok(());
        };
        let full = match self.content(cx, key, &[])? {
            Some(content) => self.is_full(cx, key, &content)?,
            None => self.empty_now(cx, key, &[])? != Some(true),
        };
        if !full {
            return Err(self.refuse(at, Why::Content));
        }
        self.pointers_full(cx, key, held, fuel, at)
    }

    /// When a value of type `ty` stands in the cell at `key` and is a
    /// pointer, the cell it points to holds a value. `Ptr(T, static)` has
    /// no content the checker knows.
    fn pointers_full(
        &mut self,
        cx: &Context,
        key: &PlaceValue,
        ty: &Value,
        fuel: u32,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(pointee) = self.pointee_of(ty)? else {
            return Ok(());
        };
        let behind = cx.env().resolve(&PlaceValue::Val(Rc::new(key.clone())));
        self.full_behind(cx, &behind, &pointee, fuel, at)
    }

    /// `T` when a type is `Ptr(T, id)` with `id` another region than
    /// `static`.
    fn pointee_of(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let Some(ptr) = builtins.ptr else {
            return Ok(None);
        };
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Global(id, spine) = ty.kind() else {
            return Ok(None);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        if *id != ptr {
            return Ok(None);
        }
        if let (Some(region), Some(fixed)) = (args.get(1), builtins.static_region) {
            let region = whnf(self.kernel, region)?;
            if matches!(region.kind(), ValueKind::Global(id, spine) if *id == fixed && spine.is_empty())
            {
                return Ok(None);
            }
        }
        Ok(args.first().cloned())
    }

    /// Whether the exit `tail` hands back, as field `field` of its value,
    /// what the cell at `key` holds there.
    fn hands_back(
        &mut self,
        cx: &Context,
        tail: TermId,
        key: &PlaceValue,
        field: u32,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let at = self.origin(tail);
        if hands_out(store, tail) {
            // A loop that ends the body: each of its exits gives the tuple.
            let mut exits = Vec::new();
            self.exits(cx, tail, None, &mut exits)?;
            for (inner, fields) in exits {
                let Some(&given) = fields.get(field as usize) else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let given = eval(self.kernel, inner.env(), given)?;
                let Some(twin) = inner.env().twin(key) else {
                    return Err(self.refuse(at, Why::Twin));
                };
                if !conv(self.kernel, inner.depth(), &given, &twin)? {
                    return Err(self.refuse(at, Why::Twin));
                }
            }
            return Ok(());
        }
        let value = eval(self.kernel, cx.env(), tail)?;
        let given = crate::eval::project(self.kernel, &value, field, at)?;
        if let Some(Term::App(head, args)) = store.term(tail) {
            let args = store.terms(args).to_vec();
            for (place, out) in self.writers(cx, head, &args, at)? {
                if !place.same_cell(key) {
                    continue;
                }
                // The writer is passed on: what the callee leaves is what
                // this function leaves.
                let Some(out) = out else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let left = crate::eval::project(self.kernel, &value, out, at)?;
                return if conv(self.kernel, cx.depth(), &given, &left)? {
                    Ok(())
                } else {
                    Err(self.refuse(at, Why::Twin))
                };
            }
        }
        let Some(twin) = cx.env().twin(key) else {
            return Err(self.refuse(at, Why::Twin));
        };
        if conv(self.kernel, cx.depth(), &given, &twin)? {
            Ok(())
        } else {
            Err(self.refuse(at, Why::Twin))
        }
    }

    /// A runtime read needs the content full; a read of a linear content
    /// moves it out (`lang.md` 2.10), and the twin after it may say so.
    fn read(
        &mut self,
        cx: &Context,
        cell: PlaceId,
        ops: &mut Vec<Owed>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let place = self.place(cx, cell, at)?;
        let held = cells::read_type(self.kernel, cx, cell, at)?;
        self.read_at(cx, place, &held, ops, at)
    }

    /// A runtime read of the cell at `place`, which holds a `held`.
    fn read_at(
        &mut self,
        cx: &Context,
        place: PlaceValue,
        held: &Value,
        ops: &mut Vec<Owed>,
        at: Origin,
    ) -> Result<(), Refusal> {
        // A cell with no twin holds a value no fact knows, full: a
        // parameter's cell and every cell reachable from it, or a local
        // bound to its value.
        if let Some(content) = self.content(cx, &place, ops)?
            && !self.is_full(cx, &place, &content)?
        {
            return Err(self.refuse(at, Why::Content));
        }
        if !matches!(
            class::class_of(self.kernel, cx, held)?,
            Class4::Many | Class4::Zero
        ) {
            owe(cx, ops, Op::Move(place));
        }
        Ok(())
    }

    /// Whether the content of the cell at `place` is full: `.Init(v)` for
    /// one cell, and every cell `.Init` for the twin of a whole array, by
    /// the content or by a fact in scope (`lang.md` 2.10).
    fn is_full(
        &mut self,
        cx: &Context,
        place: &PlaceValue,
        content: &Value,
    ) -> Result<bool, Refusal> {
        if self.settled_of(cx, place, content).is_some_and(|s| s.full) {
            return Ok(true);
        }
        if let Some(list) = self.cell_of_list(content)
            && self.full_list(cx, &list)?
        {
            return Ok(true);
        }
        let whole = match cx.env().twin_at(place) {
            Some((level, _)) => match cx.at_level(level).map(|local| local.ty.clone()) {
                Some(ty) => self.list_elem(&ty)?.is_some(),
                None => false,
            },
            None => false,
        };
        if !whole {
            return Ok(self.full_value(cx, content)?.is_some());
        }
        let mut candidates = vec![content.clone()];
        candidates.extend(self.stated(cx, content)?);
        for candidate in candidates {
            if self.full_list(cx, &candidate)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a list of contents is every cell `.Init`: the contents of a
    /// list of values, the same full cell repeated, a list whose cells are
    /// each `.Init`, or such a list with cells replaced by full ones. A cell
    /// replaced again at an index decided equal is the later one's
    /// (`lang.md` 2.10, 3.1).
    fn full_list(&mut self, cx: &Context, list: &Value) -> Result<bool, Refusal> {
        self.every_cell(cx, list, true)
    }

    /// Whether every cell of a list of contents is `.Init` (`full`) or
    /// `.Uninit`. An `update` at an index decided equal to that of a later
    /// one is hidden by it, and a cell of the list at such an index too.
    fn every_cell(&mut self, cx: &Context, list: &Value, full: bool) -> Result<bool, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let wanted = if full { builtins.init } else { builtins.uninit };
        let is_wanted =
            |cell: &Value| matches!(cell.kind(), ValueKind::Ctor(id, _) if Some(*id) == wanted);
        let mut hidden: Vec<Value> = Vec::new();
        let mut position: u64 = 0;
        let mut at = list.clone();
        for _ in 0..1_000_000u32 {
            // `update`, `contents` and `replicate` are read as they stand:
            // unfolded, each is stuck on a variable it recurses on.
            let known = [builtins.update, builtins.contents, builtins.replicate];
            let as_it_stands = matches!(
                at.kind(),
                ValueKind::Global(id, spine) if known.contains(&Some(*id)) && spine.len() == 1
            );
            if !as_it_stands {
                at = whnf(self.kernel, &at)?;
            }
            let next = match at.kind() {
                ValueKind::Ctor(id, _) if Some(*id) == builtins.nil => return Ok(true),
                ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                    let (Some(head), Some(tail)) = (args.get(1), args.get(2)) else {
                        return Ok(false);
                    };
                    let here = Value::new(ValueKind::Nat(position.into()));
                    position = position.saturating_add(1);
                    if !self.hides(cx, &hidden, &here)? {
                        let head = whnf(self.kernel, head)?;
                        if !is_wanted(&head) {
                            return Ok(false);
                        }
                    }
                    tail.clone()
                }
                ValueKind::Global(id, spine) => {
                    let [Elim::App(args)] = spine.as_slice() else {
                        return Ok(false);
                    };
                    if Some(*id) == builtins.contents {
                        return Ok(full);
                    }
                    if Some(*id) == builtins.replicate {
                        let Some(item) = args.last() else {
                            return Ok(false);
                        };
                        let item = whnf(self.kernel, item)?;
                        return Ok(is_wanted(&item));
                    }
                    if Some(*id) != builtins.update {
                        return Ok(false);
                    }
                    let [_, old, index, cell] = args.as_slice() else {
                        return Ok(false);
                    };
                    if !self.hides(cx, &hidden, index)? {
                        let cell = whnf(self.kernel, cell)?;
                        if !is_wanted(&cell) {
                            return Ok(false);
                        }
                        hidden.push(index.clone());
                    }
                    old.clone()
                }
                _ => return Ok(false),
            };
            at = next;
        }
        Ok(false)
    }

    /// The list of contents a cell is read out of, when the content is
    /// `content_at(list, i)` at an index nothing peeled: every cell of a
    /// list full, or every one empty, holds for that cell too.
    fn cell_of_list(&self, content: &Value) -> Option<Value> {
        let content_at = self.kernel.signature.builtins().content_at?;
        let ValueKind::Global(id, spine) = content.kind() else {
            return None;
        };
        if *id != content_at {
            return None;
        }
        match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [_, list, _] => Some(list.clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether an index is decided equal to one of `hidden`.
    fn hides(&mut self, cx: &Context, hidden: &[Value], index: &Value) -> Result<bool, Refusal> {
        for known in hidden {
            if cells::nats_equal(self.kernel, cx, known, index)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A write to a linear cell needs it empty, and a write to a field needs
    /// the record full (`lang.md` 2.10).
    fn write(
        &mut self,
        cx: &Context,
        cell: PlaceId,
        value: TermId,
        ops: &mut Vec<Owed>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let place = self.place(cx, cell, at)?;
        if through_pointer(&place) {
            // A `Ptr(T, stack)` stored in memory would outlive its frame.
            let ty = type_of(self.kernel, cx, value)?;
            self.stays(cx, &ty, at)?;
        }
        let written = eval(self.kernel, cx.env(), value)?;
        if let PlaceValue::Proj(record, _) = &place
            && let Some(content) = self.content(cx, record, ops)?
            && !self.is_full(cx, record, &content)?
        {
            return Err(self.refuse(at, Why::Content));
        }
        // A write to a field of a linear type is a write to the field's cell
        // as a whole write is: it needs that cell empty.
        let held = cells::read_type(self.kernel, cx, cell, at)?;
        let linear = !matches!(
            class::class_of(self.kernel, cx, &held)?,
            Class4::Many | Class4::Zero
        );
        if linear && self.empty_now(cx, &place, ops)? == Some(false) {
            return Err(self.refuse(at, Why::Content));
        }
        owe(cx, ops, Op::Write(place, written));
        Ok(())
    }

    /// Whether the cell at `place` is empty now: `None` when the kernel does
    /// not follow it, since an operation of the same statement changed it
    /// before (the twin check after the statement refuses that) or no twin
    /// in scope covers it. A field of a record with no twin of its own is
    /// empty when the record is, and full when it is (`lang.md` 2.10).
    fn empty_now(
        &mut self,
        cx: &Context,
        place: &PlaceValue,
        ops: &[Owed],
    ) -> Result<Option<bool>, Refusal> {
        if stale(place, ops) {
            return Ok(None);
        }
        if let Some(content) = self.content(cx, place, ops)? {
            return Ok(Some(self.is_empty_at(cx, place, &content)?));
        }
        match place {
            PlaceValue::Proj(record, _) => self.empty_now(cx, record, ops),
            // Under a twin of a place it lies in, a cell has no twin of its
            // own only while nothing moved it out or wrote it, since either
            // binds one: it is full unless a fact says otherwise.
            PlaceValue::Val(_) => match cx.env().waited_on(place) {
                Some(lvl) => {
                    let head = MemoryHead::ValAt(place.clone(), Value::var(lvl));
                    let content = Value::new(ValueKind::Memory(head, Vec::new()));
                    Ok(Some(self.is_empty(cx, &content)?))
                }
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    fn place(&mut self, cx: &Context, cell: PlaceId, at: Origin) -> Result<PlaceValue, Refusal> {
        let place = eval_place(self.kernel, cx.env(), cell, at)?;
        Ok(cx.env().resolve(&place))
    }

    /// The content of the cell at `place` now, when it has a twin: the twin,
    /// or the cell of the array's twin. An operation of the same statement on
    /// the cell before this one leaves a content the kernel does not follow,
    /// so it is refused by the twin check after the statement instead.
    fn content(
        &mut self,
        cx: &Context,
        place: &PlaceValue,
        ops: &[Owed],
    ) -> Result<Option<Value>, Refusal> {
        if stale(place, ops) {
            return Ok(None);
        }
        if let Some(twin) = cx.env().twin(place) {
            return Ok(Some(twin));
        }
        let PlaceValue::Index(array, index) = place else {
            return Ok(None);
        };
        let Some((level, twin)) = cx.env().twin_at(array) else {
            return Ok(None);
        };
        let Some(content_at) = self.kernel.signature.builtins().content_at else {
            return Ok(None);
        };
        let Some(elem) = self.twin_elem(cx, level)? else {
            return Ok(None);
        };
        // The index is a `u64` or a `Nat`; the cell is the one either form
        // of it names that a fact or the content decides full.
        // A form that is not a `Nat` does not compute, and is passed over.
        let forms = numbers_of(self.kernel.signature.builtins().nat_of_u64, index);
        let (twin, found) = self.peeled(cx, twin, &forms)?;
        if let Some(cell) = found {
            return Ok(Some(cell));
        }
        for number in forms.iter().cloned() {
            let cell = global(content_at, vec![elem.clone(), twin.clone(), number]);
            if let Ok(Some(_)) = self.full_value(cx, &cell) {
                return Ok(Some(cell));
            }
        }
        let first = forms.into_iter().next().unwrap_or_else(|| index.clone());
        Ok(Some(global(content_at, vec![elem, twin, first])))
    }

    /// The content of an array with the writes to other cells taken off: an
    /// `update` of the cell at one of `forms` gives that cell's content, and
    /// one at an index decided apart from it is passed over (`lang.md`
    /// 2.10, 3.1). What is left when neither is decided is given back.
    fn peeled(
        &mut self,
        cx: &Context,
        twin: Value,
        forms: &[Value],
    ) -> Result<(Value, Option<Value>), Refusal> {
        let Some(update) = self.kernel.signature.builtins().update else {
            return Ok((twin, None));
        };
        let mut list = twin;
        for _ in 0..10_000u32 {
            let written = match update_of(update, &list) {
                Some(parts) => Some(parts),
                None => update_of(update, &whnf(self.kernel, &list)?),
            };
            let Some((old, at, cell)) = written else {
                break;
            };
            let mut same = false;
            for number in forms {
                if cells::nats_equal(self.kernel, cx, &at, number)? {
                    same = true;
                    break;
                }
            }
            if same {
                return Ok((list, Some(cell)));
            }
            let mut apart = false;
            for number in forms {
                if self.nats_apart(cx, &at, number)? {
                    apart = true;
                    break;
                }
            }
            if !apart {
                break;
            }
            list = old;
        }
        Ok((list, None))
    }

    /// Whether two numbers that index an array are decided apart: two
    /// closed numbers that differ, or `nat` of two words a fact in scope
    /// decides apart (`lang.md` 3.1).
    fn nats_apart(&mut self, cx: &Context, one: &Value, other: &Value) -> Result<bool, Refusal> {
        let nat = self.kernel.signature.builtins().nat_of_u64;
        let first = whnf(self.kernel, one)?;
        let second = whnf(self.kernel, other)?;
        if let (ValueKind::Nat(a), ValueKind::Nat(b)) = (first.kind(), second.kind()) {
            return Ok(a != b);
        }
        let word = |value: &Value| match value.kind() {
            ValueKind::Global(id, spine) if Some(*id) == nat => match spine.as_slice() {
                [Elim::App(args)] => args.first().cloned(),
                _ => None,
            },
            _ => None,
        };
        match (word(one), word(other)) {
            (Some(a), Some(b)) => cells::words_apart(self.kernel, cx, &a, &b),
            _ => Ok(false),
        }
    }

    /// `T` of the twin of an array bound at `level`, read off its type
    /// `List(Content(T))`. The twin's value is what it was bound to, so its
    /// type is the binder's, not one read off the value.
    fn twin_elem(&mut self, cx: &Context, level: Lvl) -> Result<Option<Value>, Refusal> {
        let Some(ty) = cx.at_level(level).map(|local| local.ty.clone()) else {
            return Ok(None);
        };
        let builtins = *self.kernel.signature.builtins();
        let ty = whnf(self.kernel, &ty)?;
        let ValueKind::TypeCon(list, args) = ty.kind() else {
            return Ok(None);
        };
        if Some(*list) != builtins.list {
            return Ok(None);
        }
        let Some(content) = args.first() else {
            return Ok(None);
        };
        let content = whnf(self.kernel, content)?;
        match content.kind() {
            ValueKind::TypeCon(id, args) if Some(*id) == builtins.content => {
                Ok(args.first().cloned())
            }
            _ => Ok(None),
        }
    }

    /// The value inside a full content: the content itself when it computes
    /// to `.Init(v)`, else a fact in scope that states it (`lang.md` 3.2).
    fn full_value(&mut self, cx: &Context, content: &Value) -> Result<Option<Value>, Refusal> {
        let init = self.kernel.signature.builtins().init;
        let found = whnf(self.kernel, content)?;
        if let ValueKind::Ctor(id, args) = found.kind()
            && Some(*id) == init
        {
            return Ok(args.get(1).cloned());
        }
        for stated in self.stated(cx, content)? {
            let stated = whnf(self.kernel, &stated)?;
            if let ValueKind::Ctor(id, args) = stated.kind()
                && Some(*id) == init
            {
                return Ok(args.get(1).cloned());
            }
        }
        Ok(None)
    }

    /// Whether a content is empty: `.Uninit`, or stated so by a fact.
    fn is_empty(&mut self, cx: &Context, content: &Value) -> Result<bool, Refusal> {
        let uninit = self.kernel.signature.builtins().uninit;
        let mut candidates = vec![content.clone()];
        candidates.extend(self.stated(cx, content)?);
        for candidate in candidates {
            let found = whnf(self.kernel, &candidate)?;
            if matches!(found.kind(), ValueKind::Ctor(id, _) if Some(*id) == uninit) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What the facts in scope equate a value to: each side of an `Eq` local
    /// whose other side converts with it.
    fn stated(&mut self, cx: &Context, value: &Value) -> Result<Vec<Value>, Refusal> {
        let Some(eq) = self.kernel.signature.builtins().eq else {
            return Ok(Vec::new());
        };
        let depth = cx.depth();
        let types: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
        let mut found = Vec::new();
        for ty in types {
            let ty = whnf(self.kernel, &ty)?;
            let ValueKind::TypeCon(id, args) = ty.kind() else {
                continue;
            };
            if *id != eq {
                continue;
            }
            let (Some(left), Some(right)) = (args.get(1), args.get(2)) else {
                continue;
            };
            if conv(self.kernel, depth, left, value)? {
                found.push(right.clone());
            } else if conv(self.kernel, depth, right, value)? {
                found.push(left.clone());
            }
        }
        Ok(found)
    }

    // ---- the twin after an operation ---------------------------------------------

    /// A twin bound again after a statement holds what an operation of it
    /// prescribes, what a block, a `match` or a loop hands out, what it held
    /// (a binding under a new key), or `.Uninit` for a copyable content (the
    /// forget). Anything else is refused (`lang.md` 2.10).
    fn check_twin(
        &mut self,
        cx: &Context,
        place: Place,
        ty: &Value,
        value: TermId,
        owed: &mut Vec<Owed>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let key = eval_place_node(self.kernel, cx.env(), place, at)?;
        let key = cx.env().resolve(&key);
        let actual = eval(self.kernel, cx.env(), value)?;
        let depth = cx.depth();
        if let Some(number) = owed.iter().position(|owed| owed.op.key().same_cell(&key)) {
            let op = owed.remove(number).op;
            // A change a block, a `match` or a loop made is what it hands
            // out, or the one twin every exit of it agrees on.
            if let Op::Handed(_, twins) = &op {
                if self.handed_out(cx, &key, value, at)? {
                    return Ok(());
                }
                for (exit, twin) in twins {
                    let agrees = match twin {
                        Some(twin) => conv(self.kernel, *exit, twin, &actual)?,
                        None => false,
                    };
                    if !agrees {
                        return Err(self.refuse(at, Why::Twin));
                    }
                }
                return Ok(());
            }
            // A whole array moved out leaves every cell `.Uninit`.
            if let Op::Move(moved) = &op
                && !matches!(moved, PlaceValue::Index(..))
                && self.list_elem(ty)?.is_some()
            {
                if self.empty_list(cx, &actual)? {
                    return Ok(());
                }
                return Err(self.refuse(at, Why::Twin));
            }
            // What a callee leaves in the cell it was lent is what its result
            // says of the out twin, and nothing more: a fact after it that the
            // cell is full, or what else it states (`lang.md` 4.6).
            for expected in self.prescribed(cx, &op, &key, ty, at)? {
                if conv(self.kernel, depth, &expected, &actual)? {
                    return Ok(());
                }
            }
            // The operation ran, and then its copyable content was let go.
            // After a call with a writer the twin is the callee's out twin
            // and nothing else.
            if !matches!(op, Op::Out(..)) && self.forgets(cx, ty, &actual)? {
                return Ok(());
            }
            return Err(self.refuse(at, Why::Twin));
        }
        if let Some(now) = cx.env().twin(&key)
            && conv(self.kernel, depth, &now, &actual)?
        {
            return Ok(());
        }
        if self.made_full(cx, &key, ty, &actual)? {
            return Ok(());
        }
        if self.handed_out(cx, &key, value, at)? {
            return Ok(());
        }
        if self.forgets(cx, ty, &actual)? {
            return Ok(());
        }
        Err(self.refuse(at, Why::Twin))
    }

    /// The twin an operation prescribes for the cell at `key`: one value, or
    /// one for each form of an index, a `u64` read as `nat(i)` or a `Nat`.
    fn prescribed(
        &mut self,
        cx: &Context,
        op: &Op,
        key: &PlaceValue,
        ty: &Value,
        at: Origin,
    ) -> Result<Vec<Value>, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let (Some(init), Some(uninit)) = (builtins.init, builtins.uninit) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let old = cx.env().twin(key);
        let numbers = |index: &Value| numbers_of(builtins.nat_of_u64, index);
        let (place, content) = match op {
            Op::Write(place, written) => (place, Some(written.clone())),
            Op::Move(place) => (place, None),
            // What a statement hands out is checked by the twin bound to it.
            Op::Handed(..) => return Ok(Vec::new()),
            // The cell holds what the callee's out twin says, and nothing
            // else: a call whose out twin cannot be named prescribes none.
            Op::Out(_, given) => {
                let Some((level, field)) = *given else {
                    return Ok(Vec::new());
                };
                let result = match cx
                    .at_level(level)
                    .and_then(|local| local.definition.clone())
                {
                    Some(value) => value,
                    None => Value::var(level),
                };
                return Ok(vec![crate::eval::project(self.kernel, &result, field, at)?]);
            }
        };
        match place {
            PlaceValue::Index(_, index) => {
                let Some(update) = builtins.update else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let (Some(old), Some(elem)) = (old.clone(), self.list_elem(ty)?) else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let cell = match content {
                    Some(written) => ctor(init, vec![elem.clone(), written]),
                    None => ctor(uninit, vec![elem.clone()]),
                };
                let mut forms = Vec::new();
                for number in numbers(index) {
                    forms.push(whnf(self.kernel, &number)?);
                }
                let old = whnf(self.kernel, &old)?;
                Ok(forms
                    .into_iter()
                    .map(|number| {
                        global(
                            update,
                            vec![elem.clone(), old.clone(), number, cell.clone()],
                        )
                    })
                    .collect())
            }
            PlaceValue::Proj(_, field) if content.is_some() => {
                let Some(written) = content else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let Some(elem) = self.content_elem(ty)? else {
                    return Err(self.refuse(at, Why::Twin));
                };
                // The record before the write, as a fact states it or as an
                // erased read of the cell finds it: the elaborator reads the
                // fields it keeps off the cell (`lang.md` 2.10, "A record in
                // memory").
                let mut records = Vec::new();
                if let Some(old) = &old
                    && let Some(record) = self.full_value(cx, old)?
                {
                    records.push(record);
                }
                records.push(self.erased_read(cx, key)?);
                // A record whose shape is not known prescribes nothing; the
                // twin is then refused unless the other one converts.
                let mut all = Vec::new();
                for record in records {
                    if let Ok(replaced) = self.replaced(&elem, &record, *field, written.clone(), at)
                    {
                        all.push(ctor(init, vec![elem.clone(), replaced]));
                    }
                }
                Ok(all)
            }
            _ => match (content, self.content_elem(ty)?, self.list_elem(ty)?) {
                (Some(written), Some(elem), _) => Ok(vec![ctor(init, vec![elem, written])]),
                (None, Some(elem), _) => Ok(vec![ctor(uninit, vec![elem])]),
                (Some(written), None, Some(elem)) => match builtins.contents {
                    Some(contents) => Ok(vec![global(contents, vec![elem, written])]),
                    None => Err(self.refuse(at, Why::Malformed)),
                },
                _ => Err(self.refuse(at, Why::Twin)),
            },
        }
    }

    /// A record with field `field` replaced by `written`: the constructor
    /// or the tuple it computes to, or its type's one constructor applied to
    /// the fields read off it.
    fn replaced(
        &mut self,
        elem: &Value,
        record: &Value,
        field: u32,
        written: Value,
        at: Origin,
    ) -> Result<Value, Refusal> {
        let record = whnf(self.kernel, record)?;
        match record.kind() {
            ValueKind::Ctor(id, args) => {
                let Some((params, _)) = crate::eval::ctor_shape(self.kernel, *id) else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let mut args = args.clone();
                match args.get_mut(params + field as usize) {
                    Some(slot) => *slot = written,
                    None => return Err(self.refuse(at, Why::Twin)),
                }
                Ok(ctor(*id, args))
            }
            ValueKind::Tuple(fields) => {
                let mut fields = fields.clone();
                match fields.get_mut(field as usize) {
                    Some(slot) => *slot = written,
                    None => return Err(self.refuse(at, Why::Twin)),
                }
                Ok(Value::new(ValueKind::Tuple(fields)))
            }
            _ => self.eta_replaced(elem, &record, field, written, at),
        }
    }

    /// What an erased read of the cell at `place` is now: the value in its
    /// twin when the twin computes full, else a read that waits on the twin
    /// in scope (`lang.md` 2.10: in an erased position a cell is its
    /// content).
    fn erased_read(&mut self, cx: &Context, place: &PlaceValue) -> Result<Value, Refusal> {
        let init = self.kernel.signature.builtins().init;
        if let Some(twin) = cx.env().twin(place) {
            let twin = whnf(self.kernel, &twin)?;
            if let ValueKind::Ctor(id, args) = twin.kind()
                && Some(*id) == init
                && let [_, held] = args.as_slice()
            {
                return Ok(held.clone());
            }
        }
        let head = match cx.env().waited_on(place) {
            Some(lvl) => MemoryHead::ReadAt(place.clone(), Value::var(lvl)),
            None => MemoryHead::Read(place.clone()),
        };
        Ok(Value::new(ValueKind::Memory(head, Vec::new())))
    }

    /// The first twin of a local array holds the contents of the list it was
    /// bound to: every cell full of its item (`lang.md` 2.10).
    fn made_full(
        &mut self,
        cx: &Context,
        key: &PlaceValue,
        ty: &Value,
        actual: &Value,
    ) -> Result<bool, Refusal> {
        let PlaceValue::Cell(lvl) = key else {
            return Ok(false);
        };
        if cx.env().waited_on(key).is_some() {
            return Ok(false);
        }
        let Some(items) = cx.at_level(*lvl).and_then(|local| local.definition.clone()) else {
            return Ok(false);
        };
        let (Some(elem), Some(contents)) = (
            self.list_elem(ty)?,
            self.kernel.signature.builtins().contents,
        ) else {
            return Ok(false);
        };
        let expected = global(contents, vec![elem, items]);
        conv(self.kernel, cx.depth(), &expected, actual)
    }

    /// A record that is no constructor yet, with one field replaced: the one
    /// constructor of its type, each other field read off the record.
    fn eta_replaced(
        &mut self,
        ty: &Value,
        record: &Value,
        field: u32,
        written: Value,
        at: Origin,
    ) -> Result<Value, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        match ty.kind() {
            ValueKind::TypeCon(type_con, args) => {
                let signature = self.kernel.signature;
                let Some(decl) = signature.type_con(*type_con) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let [only] = decl.ctors.as_slice() else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let Some((params, fields)) = crate::eval::ctor_shape(self.kernel, *only) else {
                    return Err(self.refuse(at, Why::Twin));
                };
                let mut all: Vec<Value> = args.iter().take(params).cloned().collect();
                for number in 0..fields {
                    let number = u32::try_from(number).map_err(|_| self.refuse(at, Why::Limit))?;
                    if number == field {
                        all.push(written.clone());
                    } else {
                        all.push(crate::eval::project(self.kernel, record, number, at)?);
                    }
                }
                Ok(ctor(*only, all))
            }
            ValueKind::TupleTy(telescope, _) => {
                let count = binders(self.kernel, telescope, at)?.len();
                let mut all = Vec::with_capacity(count);
                for number in 0..count {
                    let number = u32::try_from(number).map_err(|_| self.refuse(at, Why::Limit))?;
                    if number == field {
                        all.push(written.clone());
                    } else {
                        all.push(crate::eval::project(self.kernel, record, number, at)?);
                    }
                }
                Ok(Value::new(ValueKind::Tuple(all)))
            }
            _ => Err(self.refuse(at, Why::Twin)),
        }
    }

    /// `T` when a type is `Content(T)`.
    fn content_elem(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let content = self.kernel.signature.builtins().content;
        let ty = whnf(self.kernel, ty)?;
        match ty.kind() {
            ValueKind::TypeCon(id, args) if Some(*id) == content => Ok(args.first().cloned()),
            _ => Ok(None),
        }
    }

    /// `T` when a type is `List(Content(T))`.
    fn list_elem(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let list = self.kernel.signature.builtins().list;
        let ty = whnf(self.kernel, ty)?;
        match ty.kind() {
            ValueKind::TypeCon(id, args) if Some(*id) == list => match args.first() {
                Some(inner) => self.content_elem(inner),
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// The forget: a copyable content may be let go, so its twin may be
    /// bound to `.Uninit`, or an array's to every cell `.Uninit` (`lang.md`
    /// 2.10).
    fn forgets(&mut self, cx: &Context, ty: &Value, actual: &Value) -> Result<bool, Refusal> {
        let uninit = self.kernel.signature.builtins().uninit;
        let (elem, many) = match (self.content_elem(ty)?, self.list_elem(ty)?) {
            (Some(elem), _) => (elem, false),
            (None, Some(elem)) => (elem, true),
            _ => return Ok(false),
        };
        if class::class_of(self.kernel, cx, &elem)? != Class4::Many {
            return Ok(false);
        }
        if many {
            return self.empty_list(cx, actual);
        }
        let found = whnf(self.kernel, actual)?;
        Ok(matches!(found.kind(), ValueKind::Ctor(id, _) if Some(*id) == uninit))
    }

    /// Whether a list of contents is every cell `.Uninit`: by its
    /// constructors, as `replicate(n, .Uninit)`, which `[.Uninit; n]` is, or
    /// such a list with cells replaced by empty ones.
    fn empty_list(&mut self, cx: &Context, list: &Value) -> Result<bool, Refusal> {
        self.every_cell(cx, list, false)
    }

    /// A twin bound to field `k` of the tuple a statement's block, `match` or
    /// loop hands out: at each place the value leaves by, field `k` is the
    /// twin of the cell there (`lang.md` 2.7, 2.10).
    fn handed_out(
        &mut self,
        cx: &Context,
        key: &PlaceValue,
        value: TermId,
        at: Origin,
    ) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let Some(Term::Proj(tuple, field, _)) = store.term(value) else {
            return Ok(false);
        };
        let Some(Term::Var(ix)) = store.term(tuple) else {
            return Ok(false);
        };
        let Some(level) = cx.depth().0.checked_sub(ix.0 + 1).map(Lvl) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let Some(number) = self.statements.iter().position(|s| s.level == level) else {
            return Ok(false);
        };
        let (outer, term) = match self.statements.get(number) {
            Some(statement) => (statement.cx.clone(), statement.value),
            None => return Ok(false),
        };
        let mut exits = Vec::new();
        self.exits(&outer, term, None, &mut exits)?;
        if exits.is_empty() {
            return Ok(false);
        }
        let mut given_at = Vec::with_capacity(exits.len());
        for (inner, fields) in exits {
            let Some(&given) = fields.get(field as usize) else {
                return Ok(false);
            };
            let given = eval(self.kernel, inner.env(), given)?;
            let Some(twin) = inner.env().twin(key) else {
                return Ok(false);
            };
            if !conv(self.kernel, inner.depth(), &given, &twin)? {
                return Ok(false);
            }
            given_at.push((inner, twin));
        }
        // What the content is after the statement is decided at each exit.
        let (mut full, mut empty) = (true, true);
        for (inner, twin) in &given_at {
            full = full && self.is_full(inner, key, twin)?;
            empty = empty && self.is_empty_at(inner, key, twin)?;
        }
        self.settled.push(Settled {
            level: cx.depth(),
            twin: None,
            full,
            empty,
        });
        Ok(true)
    }

    /// What the exits of the statement a twin was handed out by decided of
    /// its content, when `content` is that twin (`lang.md` 2.7).
    fn settled_of(&self, cx: &Context, place: &PlaceValue, content: &Value) -> Option<Settled> {
        let (level, twin) = cx.env().twin_at(place)?;
        if !twin.same(content) {
            return None;
        }
        self.settled
            .iter()
            .rev()
            .find(|s| s.level == level && s.twin.as_ref().is_some_and(|kept| kept.same(&twin)))
            .cloned()
    }

    /// Whether the content of the cell at `place` is empty: `.Uninit`, or
    /// every cell `.Uninit` for the twin of a whole array, by the content or
    /// by a fact in scope, or at every exit of the statement that handed it
    /// out.
    fn is_empty_at(
        &mut self,
        cx: &Context,
        place: &PlaceValue,
        content: &Value,
    ) -> Result<bool, Refusal> {
        if self.settled_of(cx, place, content).is_some_and(|s| s.empty) {
            return Ok(true);
        }
        if let Some(list) = self.cell_of_list(content)
            && self.empty_list(cx, &list)?
        {
            return Ok(true);
        }
        let whole = match cx.env().twin_at(place) {
            Some((level, _)) => match cx.at_level(level).map(|local| local.ty.clone()) {
                Some(ty) => self.list_elem(&ty)?.is_some(),
                None => false,
            },
            None => false,
        };
        if !whole {
            return self.is_empty(cx, content);
        }
        let mut candidates = vec![content.clone()];
        candidates.extend(self.stated(cx, content)?);
        for candidate in candidates {
            if self.empty_list(cx, &candidate)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The twins a block, a `match` or a loop owes the statement after it:
    /// each cell from outside it that one of its exits leaves with another
    /// twin than the one it found. The change reaches the enclosing block,
    /// so a twin of the cell is bound again after the statement, to what
    /// the value hands out (`lang.md` 2.7, 2.10).
    fn handed(&mut self, cx: &Context, value: TermId) -> Result<Vec<Owed>, Refusal> {
        let mut exits = Vec::new();
        self.leaves(cx, value, &mut Vec::new(), &mut exits)?;
        let exits: Vec<Context> = exits.into_iter().map(|(exit, _)| exit).collect();
        let mut keys: Vec<PlaceValue> = Vec::new();
        for exit in &exits {
            for key in self.changed(cx, exit)? {
                if !keys.iter().any(|known| known.same_cell(&key)) {
                    keys.push(key);
                }
            }
        }
        // A change under a cell that changed as well is the change of that
        // cell.
        let whole: Vec<PlaceValue> = keys
            .iter()
            .filter(|key| !keys.iter().any(|other| key.is_under(other)))
            .cloned()
            .collect();
        let mut owed = Vec::with_capacity(whole.len());
        for key in whole {
            let twins = exits
                .iter()
                .map(|exit| (exit.depth(), exit.env().twin(&key)))
                .collect();
            owed.push(Owed {
                op: Op::Handed(key, twins),
                required: true,
            });
        }
        Ok(owed)
    }

    /// The cells from outside `cx` whose twin at the context `exit`, which
    /// stands under `cx`, is not the one they had in `cx`: each twin bound
    /// between the two, taken at the part of its place that `cx` names.
    fn changed(&mut self, cx: &Context, exit: &Context) -> Result<Vec<PlaceValue>, Refusal> {
        let (from, to) = (cx.depth(), exit.depth());
        let mut found = Vec::new();
        for level in from.0..to.0 {
            let (Some(key), _) = exit.env().notes(Lvl(level)) else {
                continue;
            };
            let Some(key) = outer_part(&key, from, to) else {
                continue;
            };
            let same = match (cx.env().twin(&key), exit.env().twin(&key)) {
                (Some(before), Some(after)) => conv(self.kernel, to, &before, &after)?,
                _ => false,
            };
            if !same {
                found.push(key);
            }
        }
        Ok(found)
    }

    /// A binding read again where the exits of a statement are looked for,
    /// with what the walk knew of it there: a statement that hands twins
    /// out is known by its level, and a twin bound to what it hands out is
    /// decided at its exits again, so that the content is known full or
    /// empty as it was the first time (`lang.md` 2.7, 2.10). It gives the
    /// context under the binding, and whether a statement was noted.
    fn read_again(
        &mut self,
        cx: &Context,
        data: &lus_core::term::LetData,
        at: Origin,
    ) -> Result<(Context, bool), Refusal> {
        let store = self.kernel.store;
        let ty = eval(self.kernel, cx.env(), data.ty)?;
        let value = eval(self.kernel, cx.env(), data.value)?;
        if let Some(place) = data.twin_of {
            let key = eval_place_node(self.kernel, cx.env(), place, at)?;
            let key = cx.env().resolve(&key);
            let before = self.settled.len();
            // What cannot be decided again is not known: the twin is then
            // read by its value alone.
            let decided = matches!(self.handed_out(cx, &key, data.value, at), Ok(true));
            if decided && let Some(settled) = self.settled.get_mut(before) {
                settled.twin = Some(value.clone());
            }
        }
        let pushed = data.twin_of.is_none() && hands_out(store, data.value);
        if pushed {
            self.statements.push(Statement {
                cx: cx.clone(),
                value: data.value,
                level: cx.depth(),
            });
        }
        let local = Local {
            ty,
            definition: Some(value),
        };
        let inner = cells::push_binder(
            self.kernel,
            cx,
            local,
            Closedness::As(data.value, cx.depth()),
            data.twin_of,
            at,
        );
        if inner.is_err() {
            self.forget_statement(pushed);
        }
        Ok((inner?, pushed))
    }

    /// Takes off the statement [`Walk::read_again`] noted, when it noted one.
    fn forget_statement(&mut self, pushed: bool) {
        if pushed {
            self.statements.pop();
        }
    }

    /// The contexts a value leaves by: the end of each block and branch it
    /// ends with, and each exit of a loop. A call of a loop's own name, or
    /// of the name of a loop the walk is in, is a turn and no exit.
    fn leaves(
        &mut self,
        cx: &Context,
        term: TermId,
        turns: &mut Vec<Lvl>,
        found: &mut Tails,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let done = (|| -> Result<(), Refusal> {
            let Some(node) = store.term(term) else {
                return Err(self.refuse(at, Why::Malformed));
            };
            match node {
                Term::Let(id) => {
                    let Some(data) = store.let_data(id) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let (inner, pushed) = self.read_again(cx, &data, at)?;
                    let done = self.leaves(&inner, data.body, turns, found);
                    self.forget_statement(pushed);
                    done
                }
                Term::Match(id) => {
                    let Some(data) = store.match_data(id) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let ty = type_of(self.kernel, cx, data.scrutinee)?;
                    let ty = whnf(self.kernel, &ty)?;
                    for branch in store.branches(data.branches).to_vec() {
                        let inner = self.open_branch(cx, &ty, &branch, at)?;
                        self.leaves(&inner, branch.body, turns, found)?;
                    }
                    if let Some(default) = data.default {
                        self.leaves(cx, default, turns, found)?;
                    }
                    Ok(())
                }
                Term::App(head, _) => match store.term(head) {
                    Some(Term::Fix(id))
                        if store
                            .fix_data(id)
                            .is_some_and(|data| data.kind == FixKind::Loop) =>
                    {
                        self.loop_leaves(cx, id, turns, found, at)
                    }
                    Some(Term::Var(ix)) => {
                        let lvl = cx.depth().0.checked_sub(ix.0 + 1).map(Lvl);
                        let turn = lvl.is_some_and(|lvl| {
                            turns.contains(&lvl) || self.loops.iter().any(|l| l.itself == lvl)
                        });
                        if !turn {
                            found.push((cx.clone(), term));
                        }
                        Ok(())
                    }
                    _ => {
                        found.push((cx.clone(), term));
                        Ok(())
                    }
                },
                Term::Fix(id)
                    if store
                        .fix_data(id)
                        .is_some_and(|data| data.kind == FixKind::Loop) =>
                {
                    self.loop_leaves(cx, id, turns, found, at)
                }
                _ => {
                    found.push((cx.clone(), term));
                    Ok(())
                }
            }
        })();
        leave(self.kernel);
        done
    }

    fn loop_leaves(
        &mut self,
        cx: &Context,
        id: FixId,
        turns: &mut Vec<Lvl>,
        found: &mut Tails,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let (opened, _) = self.open(cx, data.telescope, at)?;
        let inner = self.push_self(&opened, cx, id, at)?;
        turns.push(opened.depth());
        let done = self.leaves(&inner, data.body, turns, found);
        turns.pop();
        done
    }

    /// Every place a value leaves by, with the fields of the tuple it leaves
    /// with, under the context there. A loop leaves by each exit of its
    /// body; a call of the loop's own name is the next turn, not an exit.
    fn exits(
        &mut self,
        cx: &Context,
        term: TermId,
        itself: Option<Lvl>,
        found: &mut Vec<(Context, Vec<TermId>)>,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let done = (|| -> Result<(), Refusal> {
            let Some(node) = store.term(term) else {
                return Err(self.refuse(at, Why::Malformed));
            };
            match node {
                Term::Let(id) => {
                    let Some(data) = store.let_data(id) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let (inner, pushed) = self.read_again(cx, &data, at)?;
                    let done = self.exits(&inner, data.body, itself, found);
                    self.forget_statement(pushed);
                    done
                }
                Term::Match(id) => {
                    let Some(data) = store.match_data(id) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let ty = type_of(self.kernel, cx, data.scrutinee)?;
                    let ty = whnf(self.kernel, &ty)?;
                    for branch in store.branches(data.branches).to_vec() {
                        let inner = self.open_branch(cx, &ty, &branch, at)?;
                        self.exits(&inner, branch.body, itself, found)?;
                    }
                    if let Some(default) = data.default {
                        self.exits(cx, default, itself, found)?;
                    }
                    Ok(())
                }
                Term::Tuple(_, fields) => {
                    found.push((cx.clone(), store.terms(fields).to_vec()));
                    Ok(())
                }
                Term::App(head, _) => match (store.term(head), itself) {
                    (Some(Term::Var(ix)), Some(lvl))
                        if cx.depth().0.checked_sub(ix.0 + 1) == Some(lvl.0) =>
                    {
                        Ok(())
                    }
                    (Some(Term::Fix(id)), _) => self.loop_exits(cx, id, found, at),
                    _ => Err(self.refuse(at, Why::Twin)),
                },
                Term::Fix(id) => self.loop_exits(cx, id, found, at),
                _ => Err(self.refuse(at, Why::Twin)),
            }
        })();
        leave(self.kernel);
        done
    }

    fn loop_exits(
        &mut self,
        cx: &Context,
        id: FixId,
        found: &mut Vec<(Context, Vec<TermId>)>,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let (opened, _) = self.open(cx, data.telescope, at)?;
        let inner = self.push_self(&opened, cx, id, at)?;
        self.exits(&inner, data.body, Some(opened.depth()), found)
    }

    // ---- the end of a cell ------------------------------------------------------------

    /// The cells at `cells` die at the `}` of their block, which each tail
    /// ends: the content of each must be `.Uninit` or of class `*` then
    /// (`lang.md` 2.10). A tail that uses the cell at runtime hands its
    /// content on, and a call of a loop's own name at `itself` hands the
    /// state to the next turn.
    fn at_the_end(
        &mut self,
        cells: &[Lvl],
        tails: &Tails,
        itself: Option<Lvl>,
    ) -> Result<(), Refusal> {
        for (cx, tail) in tails {
            if let Some(lvl) = itself
                && self.calls(cx, *tail, lvl)
            {
                continue;
            }
            for &cell in cells {
                // Moved out whole by the statement before this value: the
                // cell dies empty here.
                if let Some(number) = self
                    .waiting
                    .iter()
                    .position(|&(end, lvl)| end == *tail && lvl == cell)
                {
                    self.waiting.remove(number);
                    continue;
                }
                let Some((twin, content)) = cx.env().twin_at(&PlaceValue::Cell(cell)) else {
                    // No twin: the cell holds the value it was bound to, and
                    // the count of its uses is the rule of marks.
                    continue;
                };
                if self.uses(cx, *tail, cell)? {
                    continue;
                }
                let Some(ty) = cx.at_level(twin).map(|local| local.ty.clone()) else {
                    return Err(self.refuse(self.origin(*tail), Why::Malformed));
                };
                let settled = self.settled_of(cx, &PlaceValue::Cell(cell), &content);
                if !settled.is_some_and(|s| s.empty) && !self.may_die(cx, &ty, &content)? {
                    return Err(self.refuse(self.origin(*tail), Why::Dies));
                }
            }
        }
        Ok(())
    }

    /// Whether a content of type `ty` may die: its type is copyable, or it
    /// is empty, every cell of it when it is an array's.
    fn may_die(&mut self, cx: &Context, ty: &Value, content: &Value) -> Result<bool, Refusal> {
        let (elem, many) = match (self.content_elem(ty)?, self.list_elem(ty)?) {
            (Some(elem), _) => (elem, false),
            (None, Some(elem)) => (elem, true),
            _ => return Ok(true),
        };
        if matches!(
            class::class_of(self.kernel, cx, &elem)?,
            Class4::Many | Class4::Zero
        ) {
            return Ok(true);
        }
        if !many {
            return self.is_empty(cx, content);
        }
        let mut candidates = vec![content.clone()];
        candidates.extend(self.stated(cx, content)?);
        for candidate in candidates {
            if self.empty_list(cx, &candidate)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a term is a call of the variable at `lvl`.
    fn calls(&self, cx: &Context, term: TermId, lvl: Lvl) -> bool {
        let store = self.kernel.store;
        let Some(Term::App(head, _)) = store.term(term) else {
            return false;
        };
        let Some(Term::Var(ix)) = store.term(head) else {
            return false;
        };
        cx.depth().0.checked_sub(ix.0 + 1) == Some(lvl.0)
    }

    /// Whether a term uses the variable at `lvl`, or a place of it, where it
    /// runs. A function or a loop in it is taken to use it.
    fn uses(&mut self, cx: &Context, term: TermId, lvl: Lvl) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        match node {
            Term::Var(ix) => Ok(cx.depth().0.checked_sub(ix.0 + 1) == Some(lvl.0)),
            Term::Read(cell) => {
                let place = self.place(cx, cell, at)?;
                Ok(root(&place) == Some(lvl))
            }
            Term::Write(cell, value) => {
                let place = self.place(cx, cell, at)?;
                Ok(root(&place) == Some(lvl) || self.uses(cx, value, lvl)?)
            }
            Term::App(head, args) => {
                if self.uses(cx, head, lvl)? {
                    return Ok(true);
                }
                let args = store.terms(args).to_vec();
                for (arg, runs) in args.iter().zip(self.args_run(cx, head, &args, at)?) {
                    if runs && self.uses(cx, *arg, lvl)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Term::Tuple(ty, fields) => {
                let fields = store.terms(fields).to_vec();
                for (field, runs) in fields.iter().zip(self.fields_run(cx, ty, &fields, at)?) {
                    if runs && self.uses(cx, *field, lvl)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Term::List(_, fields) => {
                for field in store.terms(fields).to_vec() {
                    if self.uses(cx, field, lvl)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Term::Proj(inner, field, _) => {
                Ok(self.field_runs(cx, term, inner, field)? && self.uses(cx, inner, lvl)?)
            }
            Term::Repeat(_, value, _) => self.uses(cx, value, lvl),
            Term::Lam(..) | Term::Fix(_) | Term::Let(_) | Term::Match(_) => Ok(true),
            _ => Ok(false),
        }
    }

    // ---- the frame ---------------------------------------------------------------------

    /// Whether a value of type `ty` holds a `Ptr(T, stack)` where it runs:
    /// the pointer itself, a cell or a field that holds one, or a runtime
    /// field of a tuple that does (`lang.md` 4.2).
    fn holds_stack(&mut self, cx: &Context, ty: &Value, fuel: u32) -> Result<bool, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let (Some(ptr), Some(stack)) = (builtins.ptr, builtins.stack) else {
            return Ok(false);
        };
        let Some(fuel) = fuel.checked_sub(1) else {
            return Ok(false);
        };
        let ty = whnf(self.kernel, ty)?;
        match ty.kind() {
            ValueKind::Global(id, spine) if *id == ptr => {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(false);
                };
                if let Some(region) = args.get(1) {
                    let region = whnf(self.kernel, region)?;
                    if matches!(region.kind(), ValueKind::Global(id, spine) if *id == stack && spine.is_empty())
                    {
                        return Ok(true);
                    }
                }
                match args.first() {
                    Some(held) => self.holds_stack(cx, held, fuel),
                    None => Ok(false),
                }
            }
            ValueKind::TypeCon(_, args) => {
                if class::class_of(self.kernel, cx, &ty)? == Class4::Zero {
                    return Ok(false);
                }
                for arg in args.clone() {
                    if self.holds_stack(cx, &arg, fuel)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ValueKind::TupleTy(telescope, _) => {
                let at = Origin::CHECKER;
                let list = binders(self.kernel, telescope, at)?;
                let mut inner = cx.clone();
                let mut vars = Vec::with_capacity(list.len());
                for binder in &list {
                    let field = binder_type(self.kernel, telescope, binder, &vars)?;
                    if binder.written != Written::Ghost && self.holds_stack(&inner, &field, fuel)? {
                        return Ok(true);
                    }
                    vars.push(Value::var(inner.depth()));
                    inner = inner.push(Local {
                        ty: field,
                        definition: None,
                    });
                }
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    /// A `Ptr(T, stack)` never leaves its frame: a value of type `ty` that
    /// goes where it would is refused (`lang.md` 4.2).
    fn stays(&mut self, cx: &Context, ty: &Value, at: Origin) -> Result<(), Refusal> {
        if self.holds_stack(cx, ty, FUEL)? {
            Err(self.refuse(at, Why::Frame))
        } else {
            Ok(())
        }
    }

    /// A function returns no `Ptr(T, stack)`: its frame ends when it
    /// returns.
    fn returns_no_stack(&mut self, ty: &Value, at: Origin) -> Result<(), Refusal> {
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Pi(telescope, result, _) = ty.kind() else {
            return Ok(());
        };
        let list = binders(self.kernel, telescope, at)?;
        let mut cx = Context::new();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let field = binder_type(self.kernel, telescope, binder, &vars)?;
            vars.push(Value::var(cx.depth()));
            cx = cx.push(Local {
                ty: field,
                definition: None,
            });
        }
        let result = crate::eval::open_call(self.kernel, telescope, result, &vars, at)?;
        self.stays(&cx, &result, at)
    }

    /// A tail call reuses the frame, so it passes no `Ptr(T, stack)`: a
    /// call of the definition itself or of another of its cycle, or of the
    /// local function at `itself`, at the end of its body (`lang.md` 4.2, 5).
    fn tail_calls(&mut self, tails: &Tails, itself: Option<Lvl>) -> Result<(), Refusal> {
        let store = self.kernel.store;
        for (cx, tail) in tails {
            let Some(Term::App(head, args)) = store.term(*tail) else {
                continue;
            };
            let recursive = match store.term(head) {
                Some(Term::Global(id)) => id == self.kernel.global || self.cycle.contains(&id),
                Some(Term::Var(ix)) => {
                    itself.is_some() && cx.depth().0.checked_sub(ix.0 + 1) == itself.map(|l| l.0)
                }
                _ => false,
            };
            if !recursive {
                continue;
            }
            let at = self.origin(*tail);
            let args = store.terms(args).to_vec();
            for (arg, runs) in args.iter().zip(self.args_run(cx, head, &args, at)?) {
                if runs {
                    let ty = type_of(self.kernel, cx, *arg)?;
                    self.stays(cx, &ty, at)?;
                }
            }
        }
        Ok(())
    }

    // ---- binders --------------------------------------------------------------------

    /// The binders of a function or of a loop's state, each a twin when it
    /// says so: a parameter's twin holds what its signature states.
    fn open(
        &mut self,
        cx: &Context,
        telescope: lus_core::ids::TelescopeId,
        at: Origin,
    ) -> Result<(Context, Vec<Lvl>), Refusal> {
        let store = self.kernel.store;
        let Some(list) = store.telescope(telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut inner = cx.clone();
        let mut cells = Vec::new();
        for binder in list.iter().copied() {
            if !binder.key && binder.written != Written::Ghost && binder.twin_of.is_none() {
                cells.push(inner.depth());
            }
            let ty = eval(self.kernel, inner.env(), binder.ty)?;
            let closedness = if binder.key {
                Closedness::Key
            } else if binder.written == Written::Ghost {
                Closedness::Closed
            } else {
                Closedness::ByType
            };
            let local = Local {
                ty,
                definition: None,
            };
            inner = cells::push_binder(self.kernel, &inner, local, closedness, binder.twin_of, at)?;
        }
        Ok((inner, cells))
    }

    fn push_self(
        &mut self,
        scope: &Context,
        outer: &Context,
        id: FixId,
        at: Origin,
    ) -> Result<Context, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let env: Env = outer.env().clone();
        let ty = Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), data.telescope),
            Closure::Term {
                env,
                term: data.result,
            },
            lus_core::term::PiClass::Computed,
        ));
        Ok(scope.push(Local {
            ty,
            definition: None,
        }))
    }

    /// A loop or a local function: its body sees its state or its parameters
    /// and its own name. A loop's state carries each twin it changes, so a
    /// call of its name hands the next turn the twins as they are there.
    fn go_fix(&mut self, cx: &Context, id: FixId, at: Origin) -> Result<(), Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let (opened, cells) = self.open(cx, data.telescope, at)?;
        if data.kind == FixKind::Loop {
            // A loop's state is carried from turn to turn and never holds a
            // `Ptr(T, stack)` (`lang.md` 4.2).
            for &cell in &cells {
                if let Some(ty) = opened.at_level(cell).map(|local| local.ty.clone()) {
                    self.stays(&opened, &ty, at)?;
                }
            }
        }
        let itself = opened.depth();
        let inner = self.push_self(&opened, cx, id, at)?;
        let looping = data.kind == FixKind::Loop;
        if looping {
            let carried = (cx.depth().0..opened.depth().0)
                .filter_map(|level| opened.env().notes(Lvl(level)).0)
                .map(|key| (*key).clone())
                .collect();
            self.loops.push(Looping {
                itself,
                entry: cx.clone(),
                carried,
            });
        }
        let walked = self.go(&inner, data.body);
        let turns = match &walked {
            Ok(tails) if looping => self.turns(tails),
            _ => Ok(()),
        };
        if looping {
            self.loops.pop();
        }
        let tails = walked?;
        turns?;
        // A call of its own name hands the state on; any other end is the
        // `}` of the state's cells.
        self.at_the_end(&cells, &tails, Some(itself))?;
        self.tail_calls(&tails, Some(itself))?;
        if data.kind != FixKind::Loop {
            self.writers_out(cx, &opened, data.result, &tails, at)?;
            self.exits_full(cx.depth(), &opened, data.result, &tails)?;
        }
        Ok(())
    }

    /// At each call of the name of a loop the walk is in, every cell from
    /// outside that loop has the twin it had when the loop was entered,
    /// unless a state of the loop carries its twin: the next turn reads the
    /// cell as the loop found it (`lang.md` 2.10, 2.14).
    fn turns(&mut self, tails: &Tails) -> Result<(), Refusal> {
        for (cx, tail) in tails {
            let Some(looping) = self
                .loops
                .iter()
                .rev()
                .find(|looping| self.calls(cx, *tail, looping.itself))
                .cloned()
            else {
                continue;
            };
            let (from, to) = (looping.entry.depth(), cx.depth());
            for level in from.0..to.0 {
                let (Some(key), _) = cx.env().notes(Lvl(level)) else {
                    continue;
                };
                let Some(key) = outer_part(&key, from, to) else {
                    continue;
                };
                if looping
                    .carried
                    .iter()
                    .any(|carried| key.same_cell(carried) || key.is_under(carried))
                {
                    continue;
                }
                let same = match (looping.entry.env().twin(&key), cx.env().twin(&key)) {
                    (Some(before), Some(after)) => conv(self.kernel, to, &before, &after)?,
                    _ => false,
                };
                if !same {
                    return Err(self.refuse(self.origin(*tail), Why::Twin));
                }
            }
        }
        Ok(())
    }

    fn go_match(&mut self, cx: &Context, id: MatchId, at: Origin) -> Result<Tails, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        self.go_part(cx, data.scrutinee)?;
        let ty = type_of(self.kernel, cx, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        let mut tails = Vec::new();
        for branch in store.branches(data.branches).to_vec() {
            let inner = self.open_branch(cx, &ty, &branch, at)?;
            tails.extend(self.go(&inner, branch.body)?);
        }
        if let Some(default) = data.default {
            tails.extend(self.go(cx, default)?);
        }
        Ok(tails)
    }

    /// The fields a branch binds, then its hypotheses.
    fn open_branch(
        &mut self,
        cx: &Context,
        ty: &Value,
        branch: &BranchData,
        at: Origin,
    ) -> Result<Context, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let telescope = match (ty.kind(), branch.ctor) {
            (ValueKind::TypeCon(type_con, args), Some(ctor)) => {
                let (Some(owner), Some(decl)) =
                    (signature.type_con(*type_con), signature.ctor(ctor))
                else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let count = store.telescope_len(owner.params) as usize;
                let params: Vec<Value> = args.iter().take(count).cloned().collect();
                Telescope::of_term(Env::new().extend(&params), decl.fields)
            }
            (ValueKind::TupleTy(telescope, _), None) => telescope.clone(),
            _ => return Err(self.refuse(at, Why::Malformed)),
        };
        let list = binders(self.kernel, &telescope, at)?;
        let mut inner = cx.clone();
        let mut vars = Vec::with_capacity(list.len());
        for binder in &list {
            let field = binder_type(self.kernel, &telescope, binder, &vars)?;
            vars.push(Value::var(inner.depth()));
            // A field that is the twin of an earlier field's pointee is the
            // content of that cell from here on (`lang.md` 2.10).
            let local = Local {
                ty: field,
                definition: None,
            };
            inner = cells::push_binder(
                self.kernel,
                &inner,
                local,
                Closedness::ByType,
                binder.twin_of,
                at,
            )?;
        }
        let Some(hypotheses) = store.telescope(branch.hypotheses) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        for binder in hypotheses.iter().copied() {
            let held = eval(self.kernel, inner.env(), binder.ty)?;
            inner = inner.push(Local {
                ty: held,
                definition: None,
            });
        }
        Ok(inner)
    }
}

/// Notes an operation. When its cell has a twin in scope the twin is stale
/// after it and must be bound again. A cell no twin covers has a content no
/// fact knows; it may be given its first twin after the operation, the one
/// the operation prescribes.
fn owe(cx: &Context, ops: &mut Vec<Owed>, op: Op) {
    let required = cx.env().waited_on(&op.key()).is_some();
    ops.push(Owed { op, required });
}

/// Whether an operation of the statement before this one changed the cell
/// at `place` or a cell it lies in: its content is then the kernel's to
/// follow no further.
fn stale(place: &PlaceValue, ops: &[Owed]) -> bool {
    ops.iter()
        .any(|owed| owed.op.key().same_cell(place) || place.is_under(&owed.op.key()))
}

/// For each field of a result tuple type, whether a later field states the
/// content of the cell behind it: a twin of that cell, or a type that reads
/// it (`lang.md` 2.10).
fn stated_fields(
    store: &lus_core::store::TermStore,
    fields: lus_core::ids::TelescopeId,
) -> Vec<bool> {
    let Some(list) = store.telescope(fields) else {
        return Vec::new();
    };
    let mut stated = vec![false; list.len()];
    for (later, binder) in list.iter().enumerate() {
        for (number, slot) in stated.iter_mut().enumerate().take(later) {
            let Some(ix) = later
                .checked_sub(number + 1)
                .and_then(|ix| u32::try_from(ix).ok())
            else {
                continue;
            };
            let twin = binder
                .twin_of
                .is_some_and(|place| place_behind(store, place, ix));
            if twin || reads_behind(store, binder.ty, ix, 0) {
                *slot = true;
            }
        }
    }
    stated
}

/// Whether a place goes through `.deref` of the variable at `ix`.
fn place_behind(store: &lus_core::store::TermStore, place: Place, ix: u32) -> bool {
    let mut at = place;
    let mut deref = false;
    loop {
        at = match at {
            Place::Val(inner) => {
                deref = true;
                match store.place(inner) {
                    Some(next) => next,
                    None => return false,
                }
            }
            Place::Proj(inner, _, _) | Place::Index(inner, _) => match store.place(inner) {
                Some(next) => next,
                None => return false,
            },
            Place::Cell(found) => return deref && found.0 == ix,
            _ => return false,
        };
    }
}

/// Whether a term reads the cell behind the variable at `ix`, with `depth`
/// binders of its own around the part looked at. Only the forms a fact is
/// written in are looked into: a term that binds is taken to read nothing,
/// so a content it states is not trusted.
fn reads_behind(store: &lus_core::store::TermStore, term: TermId, ix: u32, depth: u32) -> bool {
    let Some(target) = ix.checked_add(depth) else {
        return false;
    };
    let place_reads = |place: lus_core::ids::PlaceId| {
        store
            .place(place)
            .is_some_and(|place| place_behind(store, place, target))
    };
    match store.term(term) {
        // `p.deref` in an erased position is `Val` of the place of `p`.
        Some(Term::Val(place)) => store.place(place).is_some_and(|node| {
            let mut at = node;
            loop {
                at = match at {
                    Place::Val(inner) | Place::Proj(inner, _, _) | Place::Index(inner, _) => {
                        match store.place(inner) {
                            Some(next) => next,
                            None => return false,
                        }
                    }
                    Place::Cell(found) => return found.0 == target,
                    _ => return false,
                };
            }
        }),
        Some(Term::Read(place)) => place_reads(place),
        Some(Term::App(head, args)) => {
            reads_behind(store, head, ix, depth)
                || store
                    .terms(args)
                    .iter()
                    .any(|&arg| reads_behind(store, arg, ix, depth))
        }
        Some(Term::Tuple(_, fields) | Term::List(_, fields)) => store
            .terms(fields)
            .iter()
            .any(|&field| reads_behind(store, field, ix, depth)),
        Some(Term::Proj(inner, _, _)) => reads_behind(store, inner, ix, depth),
        _ => false,
    }
}

/// The part of a place that names a cell from outside the locals from
/// `from` to `to`: the place itself when none of it is one of them, a
/// prefix of it when a later step is, and nothing when it starts at one.
fn outer_part(place: &PlaceValue, from: Lvl, to: Lvl) -> Option<PlaceValue> {
    let inner =
        |value: &Value| (from.0..to.0).any(|lvl| crate::matching::mentions(value, Lvl(lvl)));
    match place {
        PlaceValue::Cell(lvl) => (lvl.0 < from.0).then(|| place.clone()),
        PlaceValue::Abstract(value) | PlaceValue::Term(value) => {
            (!inner(value)).then(|| place.clone())
        }
        PlaceValue::Static => None,
        PlaceValue::Val(below) | PlaceValue::Proj(below, _) => {
            let part = outer_part(below, from, to)?;
            if part.same_cell(below) {
                Some(place.clone())
            } else {
                Some(part)
            }
        }
        PlaceValue::Index(below, index) => {
            let part = outer_part(below, from, to)?;
            if part.same_cell(below) && !inner(index) {
                Some(place.clone())
            } else {
                Some(part)
            }
        }
    }
}

/// How deep [`Walk::holds_stack`] looks into a type.
const FUEL: u32 = 64;

/// Whether a place goes through a `.deref`: its cell is in memory that a
/// pointer or a lend reaches, not a local of this frame.
fn through_pointer(place: &PlaceValue) -> bool {
    let mut at = place;
    loop {
        at = match at {
            PlaceValue::Val(_) => return true,
            PlaceValue::Proj(inner, _) | PlaceValue::Index(inner, _) => inner,
            _ => return false,
        };
    }
}

/// Field `number` of a record value of `count` fields: the field of a
/// constructor or a tuple, or the projection of a variable. `None` for a
/// value the kernel cannot take apart.
fn field_of(value: &Value, number: u32, count: usize) -> Option<Value> {
    match value.kind() {
        ValueKind::Tuple(fields) => fields.get(number as usize).cloned(),
        ValueKind::Ctor(_, args) => {
            let params = args.len().checked_sub(count)?;
            args.get(params.checked_add(number as usize)?).cloned()
        }
        ValueKind::Var(lvl, spine) => {
            let mut spine = spine.clone();
            spine.push(Elim::Proj(number));
            Some(Value::new(ValueKind::Var(*lvl, spine)))
        }
        _ => None,
    }
}

/// The place a value stands in when it is a variable or a field of one: a
/// pointer held there points to the cell behind that place.
fn place_of_value(value: &Value) -> Option<PlaceValue> {
    let ValueKind::Var(lvl, spine) = value.kind() else {
        return None;
    };
    let mut place = PlaceValue::Cell(*lvl);
    for elim in spine {
        let Elim::Proj(field) = elim else {
            return None;
        };
        place = PlaceValue::Proj(Rc::new(place), *field);
    }
    Some(place)
}

/// The variable a place starts at, when it starts at one.
fn root(place: &PlaceValue) -> Option<Lvl> {
    let mut at = place;
    loop {
        at = match at {
            PlaceValue::Cell(lvl) => return Some(*lvl),
            PlaceValue::Val(inner) | PlaceValue::Proj(inner, _) | PlaceValue::Index(inner, _) => {
                inner
            }
            _ => return None,
        };
    }
}

/// Whether a statement's value hands changes out through a tuple: a block,
/// a `match` or a loop.
fn hands_out(store: &lus_core::store::TermStore, value: TermId) -> bool {
    match store.term(value) {
        Some(Term::Let(_) | Term::Match(_) | Term::Fix(_)) => true,
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::Fix(_))),
        _ => false,
    }
}

/// The out twins of a result type: for each field of the result tuple that
/// is the twin of the whole cell a parameter lends, the parameter's number
/// and the field's. `count` is the number of parameters the result stands
/// under; a field's place counts back past the fields before it
/// (`lang.md` 4.6).
fn out_fields(
    store: &lus_core::store::TermStore,
    result: TermId,
    count: usize,
) -> Vec<(usize, u32)> {
    let Some(Term::TupleTy(fields, _)) = store.term(result) else {
        return Vec::new();
    };
    let Some(list) = store.telescope(fields) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (at, binder) in list.iter().enumerate() {
        let Some(Place::Val(inner)) = binder.twin_of else {
            continue;
        };
        let Some(Place::Cell(ix)) = store.place(inner) else {
            continue;
        };
        let param = (ix.0 as usize)
            .checked_sub(at)
            .and_then(|back| count.checked_sub(back.saturating_add(1)));
        if let (Some(param), Ok(field)) = (param, u32::try_from(at)) {
            found.push((param, field));
        }
    }
    found
}

/// The forms of an index a content may be keyed by: `nat(i)` of a `u64`, or
/// the index itself.
fn numbers_of(nat_of_u64: Option<GlobalId>, index: &Value) -> Vec<Value> {
    let mut all = vec![index.clone()];
    if let Some(nat) = nat_of_u64 {
        all.insert(0, global(nat, vec![index.clone()]));
    }
    all
}

/// The list, the index and the cell of `update(T, list, index, cell)`,
/// when the value is that call.
fn update_of(update: GlobalId, value: &Value) -> Option<(Value, Value, Value)> {
    let ValueKind::Global(id, spine) = value.kind() else {
        return None;
    };
    if *id != update {
        return None;
    }
    match spine.as_slice() {
        [Elim::App(args)] => match args.as_slice() {
            [_, list, at, cell] => Some((list.clone(), at.clone(), cell.clone())),
            _ => None,
        },
        _ => None,
    }
}

/// A global applied to its arguments, as a value.
fn global(id: GlobalId, args: Vec<Value>) -> Value {
    Value::new(ValueKind::Global(id, vec![Elim::App(args)]))
}

/// A constructor applied to the parameters of its type and its fields.
fn ctor(id: lus_core::ids::CtorId, args: Vec<Value>) -> Value {
    Value::new(ValueKind::Ctor(id, args))
}
