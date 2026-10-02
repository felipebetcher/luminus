//! Evaluation: a term and an environment give a value.
//!
//! Every function here counts how deep it has gone and answers
//! `CoreError::TooDeep` past `MAX_DEPTH`, so a program that loops gives an
//! error and never a crash. The public entry points start the count at zero;
//! the `_at` ones take the count from a caller that is already counting, which
//! is what conversion and quoting do.
//!
//! `Cx` owns the store, the signature and the metavariables. Quoting writes
//! new terms, so it takes `&mut Cx`, and everything here takes `&Cx`: the
//! borrow checker then says, with no interior mutability and no way to panic,
//! that evaluation reads and quoting alone writes.

use std::cell::Cell;
use std::rc::Rc;

use crate::arith::rational::Rational;
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{CtorId, DecidedId, FixId, GlobalId, Lvl, Mark, MatchId, MetaId, Name};
use crate::ids::{Ix, PlaceId, TelescopeId, TermId};
use crate::integer::{IntegerType, Operation, Width, literal_of};
use crate::meta::MetaStore;
use crate::nat::{self, BigUint};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{BranchData, FixKind, Form, LendKind, MatchData, Place, Range, Role, Term};
use crate::term::{Unfold, Written};
use crate::value::{Args, Closure, Elim, Env, FormValue, Head, Lazy, MemoryHead, PlaceValue};
use crate::value::{Spine, UnfoldHead, Value};

/// A variable that a `match` gave a definition.
#[derive(Clone)]
struct Def {
    level: Lvl,
    value: Value,
    /// The number this definition was pushed with. No two pushes of a run
    /// share one, so it tells this definition from another at the same place.
    number: u64,
}

/// What a cached value rests on: one local definition, by its place on the
/// stack and the number it was pushed with. The stack cannot change
/// below a place without changing what is at that place, so this pair stands
/// for every definition that was in force.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DefStamp {
    position: u32,
    number: u64,
}

/// The local definitions that were in force at one moment. An
/// equation that waits keeps one, because its two values mean what they mean
/// under these definitions and under no others.
#[derive(Clone, Default)]
pub struct SavedDefs {
    defs: Vec<Def>,
}

impl SavedDefs {
    /// How many definitions it holds.
    pub fn len(&self) -> u32 {
        count(self.defs.len())
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    /// True when every definition of this one is in `other`, at the same
    /// place: what held here still holds there, and `other` may know more. A
    /// definition is told by the number it was pushed with, so two pushes of
    /// one value are two definitions.
    pub fn is_prefix_of(&self, other: &SavedDefs) -> bool {
        self.defs.len() <= other.defs.len()
            && self
                .defs
                .iter()
                .zip(other.defs.iter())
                .all(|(mine, theirs)| mine.number == theirs.number)
    }
}

/// What evaluation reads: the terms, the top level, the metavariables, and the
/// local definitions a `match` is in the middle of.
#[derive(Default)]
pub struct Cx {
    store: TermStore,
    signature: Signature,
    metas: MetaStore,
    defs: Vec<Def>,
    /// How many glued values were unfolded. It is a count and not a borrow, so
    /// a `Content` keeps `eval` on a shared reference.
    forces: Cell<u64>,
    /// How many local definitions were read. A `Lazy` watches it to learn
    /// whether its value rests on one.
    def_reads: Cell<u64>,
    /// How many calls may still be applied before the evaluation is cut
    /// short. A function that calls itself twice at each step goes no
    /// deeper than its argument and still never ends, so the depth alone is
    /// no limit.
    /// `None` is no limit, which is what a context is made with.
    work: Cell<Option<u64>>,
    /// The number the next `push_def` takes. It only ever goes up.
    next_number: Cell<u64>,
    /// The variables of the program in scope, by level, the outermost
    /// first: the binders held at `1` or `*` (`lang.md` 2.15). A function
    /// value stuck on one is not closed.
    program: Vec<Lvl>,
}

impl Cx {
    /// A context over what a run has built so far.
    pub fn new(store: TermStore, signature: Signature, metas: MetaStore) -> Cx {
        Cx {
            store,
            signature,
            metas,
            defs: Vec::new(),
            forces: Cell::new(0),
            def_reads: Cell::new(0),
            work: Cell::new(None),
            next_number: Cell::new(0),
            program: Vec::new(),
        }
    }

    /// Says that the variable at a level is a variable of the program: a
    /// parameter, a loop state or a name a binding or a pattern binds, held
    /// at `1` or `*` and no key (`lang.md` 2.15). Whoever brings a binder
    /// into scope and knows the class it is held at says so, and takes it
    /// back with [`Cx::leave_program`]. A variable nothing was said of is
    /// held at `0` for all evaluation knows, and a term that mentions it is
    /// closed.
    pub fn hold_in_program(&mut self, level: Lvl) {
        // A binder takes the level of one that went out of scope.
        self.leave_program(level);
        self.program.push(level);
    }

    /// Forgets every variable of the program at `depth` and above: their
    /// scope ended.
    pub fn leave_program(&mut self, depth: Lvl) {
        self.program.retain(|level| level.0 < depth.0);
    }

    /// Whether the variable at a level is a variable of the program.
    pub fn in_program(&self, level: Lvl) -> bool {
        self.program.contains(&level)
    }

    /// The terms.
    pub fn store(&self) -> &TermStore {
        &self.store
    }

    /// The terms, to add to them. Quoting is what does this.
    pub fn store_mut(&mut self) -> &mut TermStore {
        &mut self.store
    }

    /// What is known about the top level.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// What is known about the top level, to declare more. Evaluation never
    /// changes it.
    pub fn signature_mut(&mut self) -> &mut Signature {
        &mut self.signature
    }

    /// The metavariables.
    pub fn metas(&self) -> &MetaStore {
        &self.metas
    }

    /// The metavariables, to make and to solve them.
    pub fn metas_mut(&mut self) -> &mut MetaStore {
        &mut self.metas
    }

    /// Gives a variable a definition while a branch is elaborated.
    /// A value made before this is still right afterwards, because its head is
    /// forced again whenever it matters.
    pub fn push_def(&mut self, level: Lvl, value: Value) {
        let number = self.next_number.get();
        self.next_number.set(number.saturating_add(1));
        self.defs.push(Def {
            level,
            value,
            number,
        });
    }

    /// Takes the innermost local definition back off.
    pub fn pop_def(&mut self) -> bool {
        self.defs.pop().is_some()
    }

    /// How many local definitions are in force.
    pub fn def_count(&self) -> u32 {
        count(self.defs.len())
    }

    /// Drops local definitions until only `count` are left. Leaving a branch
    /// does this.
    pub fn truncate_defs(&mut self, count: u32) {
        self.defs.truncate(count as usize);
    }

    /// A copy of the local definitions in force.
    pub fn save_defs(&self) -> SavedDefs {
        SavedDefs {
            defs: self.defs.clone(),
        }
    }

    /// Puts saved definitions in force and gives back the ones that were. The
    /// caller swaps back when it is done. A definition keeps the number it was
    /// pushed with, and a saved stack is one that really stood, so a
    /// [`DefStamp`] still names one stack only: a cached value is never read
    /// under definitions it was not made under.
    pub fn swap_defs(&mut self, saved: SavedDefs) -> SavedDefs {
        SavedDefs {
            defs: std::mem::replace(&mut self.defs, saved.defs),
        }
    }

    /// What this variable is defined as, the innermost definition first. It is
    /// the one way to read a definition, so every read is counted here and a
    /// cache made over one knows it rests on it.
    pub fn def(&self, level: Lvl) -> Option<&Value> {
        let found = self.defs.iter().rev().find(|def| def.level == level)?;
        self.count_def_read();
        Some(&found.value)
    }

    /// The first level past every variable a branch gave a definition:
    /// `Lvl(0)` when none is in force. A closed type read with its binders
    /// opened from there names no defined variable, so what a branch said of
    /// a local is never read as said of a binder (`lang.md` 2.6).
    pub fn past_defs(&self) -> Lvl {
        let past = self
            .defs
            .iter()
            .map(|def| def.level.0.saturating_add(1))
            .max()
            .unwrap_or(0);
        Lvl(past)
    }

    /// Allows that many more calls, and says how many were allowed before.
    /// A context is made with no limit; whoever evaluates what a program
    /// wrote sets one, and puts back what is left of the one it found.
    /// `u64::MAX` is no limit.
    pub fn set_work(&self, calls: u64) -> u64 {
        let limit = (calls != u64::MAX).then_some(calls);
        self.work.replace(limit).unwrap_or(u64::MAX)
    }

    /// How many more calls are allowed, `u64::MAX` when nothing limits them.
    pub fn work_left(&self) -> u64 {
        self.work.get().unwrap_or(u64::MAX)
    }

    /// Counts one call against the work allowed, and is `TooDeep` when none
    /// is left.
    fn spend(&self) -> Result<(), CoreError> {
        match self.work.get() {
            None => Ok(()),
            Some(0) => Err(CoreError::TooDeep),
            Some(left) => {
                self.work.set(Some(left - 1));
                Ok(())
            }
        }
    }

    /// How many local definitions have been read. A `Lazy` notes it before and
    /// after its work.
    pub fn def_reads(&self) -> u64 {
        self.def_reads.get()
    }

    /// Counts one read of a local definition. Reading a cached value that
    /// rests on a definition is one too.
    pub(crate) fn count_def_read(&self) {
        self.def_reads.set(self.def_reads.get().saturating_add(1));
    }

    /// The stamp of the innermost local definition in force, or `None` when
    /// there is none. A value computed under it is kept with this stamp.
    pub fn innermost_def(&self) -> Option<DefStamp> {
        let last = self.defs.last()?;
        Some(DefStamp {
            position: count(self.defs.len()).saturating_sub(1),
            number: last.number,
        })
    }

    /// True while that very definition is still on the stack: the same number
    /// at the same place.
    pub fn def_is_live(&self, stamp: DefStamp) -> bool {
        self.defs
            .get(stamp.position as usize)
            .is_some_and(|def| def.number == stamp.number)
    }

    /// How many glued values `force` has unfolded: the number of `Unfold`
    /// values whose lazy part it ran for the first time. A value that was
    /// already unfolded is not counted again. Conversion is tested with it,
    /// and `--timings` will report it.
    pub fn forces(&self) -> u64 {
        self.forces.get()
    }

    /// Counts one unfolding.
    fn count_force(&self) {
        self.forces.set(self.forces.get().saturating_add(1));
    }

    /// The store, the signature and the metavariables back.
    pub fn into_parts(self) -> (TermStore, Signature, MetaStore) {
        (self.store, self.signature, self.metas)
    }
}

// ---- evaluation ------------------------------------------------------------

/// The value of a term in an environment.
pub fn eval(cx: &Cx, env: &Env, term: TermId) -> Result<Value, CoreError> {
    eval_at(cx, env, term, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn eval_at(cx: &Cx, env: &Env, term: TermId, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let node = cx.store.term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Var(ix) => env.lookup(ix).cloned().ok_or(CoreError::BadId),
        Term::Global(id) => global_value(cx, id),
        Term::TypeCon(id) => Ok(Value::TypeCon(id, no_values())),
        Term::Ctor(id) => ctor_value(cx, id, no_values(), next),
        // A solved meta is seen through by `force`, not here: the folded form
        // is what printing and the first attempt of conversion want.
        Term::Meta(id) => Ok(Value::Flex(id, Spine::new())),
        Term::Sort(level, class) => Ok(Value::Sort(level, class)),
        Term::Pi(telescope, body, class) => Ok(Value::Pi(
            Closure {
                env: env.clone(),
                telescope,
                body,
            },
            class,
        )),
        Term::Lam(telescope, body) => Ok(Value::Lam(Closure {
            env: env.clone(),
            telescope,
            body,
        })),
        Term::App(fun, args) => {
            let head = eval_at(cx, env, fun, next)?;
            let values = eval_list(cx, env, cx.store.terms(args).to_vec(), next)?;
            apply_at(cx, head, values, next)
        }
        Term::Fix(id) => fix_value(cx, id, env, next),
        // A `Let` extends the environment and leaves no trace. One whose
        // value is a call that is no term has no definition: its name is a
        // new value (rule 6 of `lang.md` 1.3).
        Term::Let(id) => {
            let data = cx.store.let_data(id).ok_or(CoreError::BadId)?;
            let value = match gives_a_new_value(cx, env, data.value, next)? {
                true => Value::Rigid(Head::Bound(id, env.clone()), Spine::new()),
                false => eval_at(cx, env, data.value, next)?,
            };
            let inner = bind(cx, env, value, data.twin_of, next)?;
            eval_at(cx, &inner, data.body, next)
        }
        Term::TupleTy(telescope, class) => Ok(Value::TupleTy(
            Closure {
                env: env.clone(),
                telescope,
                // Nothing reads this as a body; it points back at the term the
                // value came from.
                body: term,
            },
            class,
        )),
        Term::Tuple(ty, fields) => {
            let values = eval_list(cx, env, cx.store.terms(fields).to_vec(), next)?;
            let ty_env = env.clone();
            let ty = Lazy::new(move |cx, depth| eval_at(cx, &ty_env, ty, depth));
            Ok(Value::Tuple(ty, values))
        }
        Term::Proj(base, field, name) => {
            let value = eval_at(cx, env, base, next)?;
            project_at(cx, value, field, name, next)
        }
        Term::Match(id) => {
            let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee = eval_at(cx, env, data.scrutinee, next)?;
            match_value(cx, scrutinee, id, env.clone(), next)
        }
        Term::Nat(id) => cx
            .store
            .nat(id)
            .cloned()
            .map(Value::Nat)
            .ok_or(CoreError::BadId),
        Term::U64(value) => Ok(Value::U64(value)),
        Term::Integer(ty, bits) => Ok(Value::Integer(ty, bits)),
        Term::Str(id) => Ok(Value::Str(id)),
        // A decided hole has nothing to compute: it is a rigid head with no
        // spine, and a `match` on it is stuck.
        Term::Decided(id) => Ok(Value::Rigid(Head::Decided(id), Spine::new())),
        Term::Array(elem, len) => Ok(Value::Array(Rc::new((
            eval_at(cx, env, elem, next)?,
            eval_at(cx, env, len, next)?,
        )))),
        Term::Ref(ty, place) => lent_value(cx, env, LendKind::Ref, ty, place, next),
        Term::Mut(ty, place) => lent_value(cx, env, LendKind::Mut, ty, place, next),
        Term::Place(place) => Ok(Value::Place(Rc::new(eval_place(cx, env, place, next)?))),
        Term::Val(pointer) => {
            let pointer = eval_place(cx, env, pointer, next)?;
            let place = deref_place(cx, env, &pointer, next)?;
            if let Some(twin) = env.twin(&place) {
                return Ok(twin.clone());
            }
            // The content stays stuck, and it is the content at the time of
            // the twin that stopped the search (`lang.md` 2.10).
            Ok(memory(match env.waited_on(&place) {
                Some(level) => MemoryHead::ValAt(pointer, level),
                None => MemoryHead::Val(pointer),
            }))
        }
        Term::Read(place) => {
            let place = eval_place(cx, env, place, next)?;
            read_value(cx, env, place, next)
        }
        Term::Write(place, value) => Ok(memory(MemoryHead::Write(
            eval_place(cx, env, place, next)?,
            eval_at(cx, env, value, next)?,
        ))),
        Term::Lend(kind, place) => Ok(memory(MemoryHead::Lend(
            kind,
            eval_place(cx, env, place, next)?,
        ))),
        Term::List(elem, items) => list_value(cx, env, elem, items, next),
        // The value form is what the written term computes to.
        Term::Const(_, value) => eval_at(cx, env, value, next),
        Term::Repeat(elem, item, count) => {
            let replicate = cx
                .signature
                .builtins()
                .replicate
                .ok_or(CoreError::Malformed)?;
            let head = global_value(cx, replicate)?;
            let args = eval_list(cx, env, vec![elem, count, item], next)?;
            apply_at(cx, head, args, next)
        }
        Term::Form(id) => {
            let form = cx.store.form(id).ok_or(CoreError::BadId)?;
            Ok(form_value(form_parts(cx, env, form, next)?))
        }
    }
}

/// A built-in form of memory with its parts evaluated. Nothing computes on
/// one: a part is a number in lowest terms, and every other form stays as
/// it is written (`lang.md` 2.10).
fn form_parts(cx: &Cx, env: &Env, form: Form, depth: u32) -> Result<FormValue, CoreError> {
    Ok(match form {
        Form::Part(numerator, denominator) => {
            let number = |id| cx.store.nat(id).cloned().ok_or(CoreError::BadId);
            let part = Rational::new(number(numerator)?.into(), number(denominator)?.into());
            // A part is above zero: neither number of the literal is zero
            // (`lang.md` 2.11).
            match part {
                Some(part) if part.is_positive() => FormValue::Part(part),
                _ => return Err(CoreError::Malformed),
            }
        }
        Form::Cell(ty) => FormValue::Cell(eval_at(cx, env, ty, depth)?),
        Form::Frame(at) => FormValue::Frame(eval_at(cx, env, at, depth)?),
        Form::End(frame, access) => FormValue::End(
            eval_at(cx, env, frame, depth)?,
            eval_at(cx, env, access, depth)?,
        ),
        Form::Field(at, field, name) => FormValue::Field(eval_at(cx, env, at, depth)?, field, name),
        Form::Cut(access) => FormValue::Cut(eval_at(cx, env, access, depth)?),
        Form::Mend(content, parts) => FormValue::Mend(
            eval_at(cx, env, content, depth)?,
            eval_list(cx, env, cx.store.terms(parts).to_vec(), depth)?,
        ),
        Form::Bytes(id) => FormValue::Bytes(id),
        Form::Frozen(id) => FormValue::Frozen(id),
    })
}

/// A built-in form of memory as a value.
pub fn form_value(form: FormValue) -> Value {
    Value::Rigid(Head::Form(Rc::new(form)), Spine::new())
}

/// What a read of the cell at `place` gives in an erased position: the
/// value inside a full twin, and a stuck read otherwise. A field of a record
/// in memory whose content no newer twin of the field changed is the field
/// of the read of the record, so that `p.f` read is the `f` of `p.deref`
/// read (`lang.md` 2.10, "A record in memory").
fn read_value(cx: &Cx, env: &Env, place: PlaceValue, depth: u32) -> Result<Value, CoreError> {
    if let Some(value) = full_content(cx, env, &place, depth)? {
        return Ok(value);
    }
    if let PlaceValue::Proj(inner, field, name) = &place
        && env.waited_on(&place) == env.waited_on(inner)
    {
        let whole = read_value(cx, env, (**inner).clone(), depth.saturating_add(1))?;
        return project(cx, whole, *field, *name);
    }
    // A cell's content changes at each write, so a read that stays
    // stuck names the twin it waited on (`lang.md` 2.10).
    Ok(memory(match env.waited_on(&place) {
        Some(level) => MemoryHead::ReadAt(place, level),
        None => MemoryHead::Read(place),
    }))
}

/// A stuck memory operation as a value.
fn memory(head: MemoryHead) -> Value {
    Value::Rigid(Head::Memory(Rc::new(head)), Spine::new())
}

/// The environment with one more value, a twin of the place when the binder
/// is one. The place is read under the environment before the binder, as its
/// type is.
fn bind(
    cx: &Cx,
    env: &Env,
    value: Value,
    twin_of: Option<Place>,
    depth: u32,
) -> Result<Env, CoreError> {
    match twin_of {
        Some(place) => {
            let place = place_value(cx, env, place, depth)?;
            Ok(env.push_twin(value, place))
        }
        None => Ok(env.push(value)),
    }
}

/// The environment with the values of the binders of a telescope, in order,
/// each a twin when its binder is one. What a call and an opened closure put
/// under the binders goes through here, so the twin map sees the twins of a
/// signature (`lang.md` 2.10).
pub fn bind_telescope(
    cx: &Cx,
    env: &Env,
    telescope: TelescopeId,
    values: &[Value],
    depth: u32,
) -> Result<Env, CoreError> {
    let binders = cx.store.telescope(telescope).ok_or(CoreError::BadId)?;
    // Most telescopes have no twin, and then this is one pass over them.
    if binders.iter().all(|binder| binder.twin_of.is_none()) {
        return Ok(env.extend(values.iter().cloned()));
    }
    let binders = binders.to_vec();
    let mut inner = env.clone();
    for (index, value) in values.iter().enumerate() {
        inner = match binders.get(index) {
            Some(binder) => bind_binder(cx, &inner, value.clone(), binder, depth)?,
            None => inner.push(value.clone()),
        };
    }
    Ok(inner)
}

/// The environment with one more value given to a binder of a telescope:
/// a twin when the binder is one, and a binder that holds the value inside a
/// full cell stands for `.Init` of it (`lang.md` 2.10 and 2.14).
fn bind_binder(
    cx: &Cx,
    env: &Env,
    value: Value,
    binder: &crate::term::Binder,
    depth: u32,
) -> Result<Env, CoreError> {
    let Some(place) = binder.twin_of else {
        return Ok(env.push(value));
    };
    let ty = eval_at(cx, env, binder.ty, depth)?;
    match held_content(cx, &ty, value.clone(), depth)? {
        Some(content) => {
            let place = place_value(cx, env, place, depth)?;
            Ok(env.push_twin_holding(value, content, place))
        }
        None => bind(cx, env, value, Some(place), depth),
    }
}

/// The content a twin binder of type `ty` given `value` stands for when it
/// holds the value inside a full cell, `.Init(value)`: a binder whose type
/// is the cell's own, not `Content` or `List` of it, as a state a loop
/// carries a full cell by (`lang.md` 2.14). `None` for a binder that is the
/// content itself.
pub fn held_content(
    cx: &Cx,
    ty: &Value,
    value: Value,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(content), Some(list), Some(init)) = (builtins.content, builtins.list, builtins.init)
    else {
        return Ok(None);
    };
    Ok(match force_at(cx, ty.clone(), depth)? {
        Value::TypeCon(found, _) if found == content || found == list => None,
        Value::Flex(..) => None,
        _ => Some(Value::Ctor(init, Rc::from(vec![ty.clone(), value]))),
    })
}

/// The same, where a binder given a bare variable stands for that local's
/// cell as well as its value: a later binder's place of it names the local,
/// so a fact about `p.deref` in a constructor's field reads the twin of the
/// local given as `p` (`lang.md` 2.10 and 4.6).
pub fn bind_telescope_cells(
    cx: &Cx,
    env: &Env,
    telescope: TelescopeId,
    values: &[Value],
    depth: u32,
) -> Result<Env, CoreError> {
    let binders = cx.store.telescope(telescope).ok_or(CoreError::BadId)?;
    let binders = binders.to_vec();
    let mut inner = env.clone();
    for (index, value) in values.iter().enumerate() {
        let binder = binders.get(index);
        inner = match (binder.and_then(|binder| binder.twin_of), value, binder) {
            (None, Value::Rigid(Head::Var(local), spine), _) if spine.is_empty() => {
                inner.push_cell_of(value.clone(), *local)
            }
            (_, _, Some(binder)) => bind_binder(cx, &inner, value.clone(), binder, depth)?,
            (_, _, None) => inner.push(value.clone()),
        };
    }
    Ok(inner)
}

/// The place under `id`, evaluated.
pub fn eval_place(cx: &Cx, env: &Env, id: PlaceId, depth: u32) -> Result<PlaceValue, CoreError> {
    let place = cx.store.place(id).ok_or(CoreError::BadId)?;
    place_value(cx, env, place, depth)
}

/// A place with its variables and its indices evaluated. A cell is the
/// position of its binder and nothing else: the value the binder holds is
/// not part of the cell (`lang.md` 4.6). An abstract place whose variable
/// stands for a concrete place is that place.
pub fn place_value(cx: &Cx, env: &Env, place: Place, depth: u32) -> Result<PlaceValue, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    Ok(match place {
        Place::Cell(ix) => {
            // The index must reach a binder of the environment.
            env.lookup(ix).ok_or(CoreError::BadId)?;
            let position = slot(env, ix);
            PlaceValue::Cell(env.cell_of(position).unwrap_or(position))
        }
        Place::Abstract(ix) => match env.lookup(ix).ok_or(CoreError::BadId)? {
            Value::Place(concrete) => PlaceValue::clone(concrete),
            value => PlaceValue::Abstract(value.clone()),
        },
        Place::Val(inner) => {
            // A binder that stands for a local's cell holds the local's
            // value: a lend there names its cell.
            if let Some(Place::Cell(ix)) = cx.store.place(inner)
                && env.cell_of(slot(env, ix)).is_some()
            {
                let held = env.lookup(ix).cloned().ok_or(CoreError::BadId)?;
                let cell = place_value(cx, env, Place::Cell(ix), next)?;
                if let Value::Rigid(Head::Memory(operation), spine) = force_at(cx, held, next)?
                    && spine.is_empty()
                    && let MemoryHead::Lend(_, target) = &*operation
                {
                    return Ok(target.clone());
                }
                return Ok(PlaceValue::Val(Rc::new(cell)));
            }
            let inner = eval_place(cx, env, inner, next)?;
            deref_place(cx, env, &inner, next)?
        }
        Place::Proj(inner, field, name) => {
            PlaceValue::Proj(Rc::new(eval_place(cx, env, inner, next)?), field, name)
        }
        Place::Index(inner, index) => PlaceValue::Index(
            Rc::new(eval_place(cx, env, inner, next)?),
            eval_at(cx, env, index, next)?,
        ),
        // A `match` that reduces gives the place of its branch. One that is
        // stuck stays a place that holds the stuck term.
        Place::Term(term) => {
            let value = eval_at(cx, env, term, next)?;
            match force_at(cx, value, next)? {
                Value::Place(concrete) => PlaceValue::clone(&concrete),
                stuck => PlaceValue::Term(stuck),
            }
        }
        Place::Static => PlaceValue::Static,
    })
}

/// The cell the place holds a pointer or a lend to. For a pointer it is the
/// cell `Val` of the place. For a lend it is the place the lend names, since
/// the cell a lend points to is the place its type names (`lang.md` 4.6), and
/// the value of a lend is that place.
fn deref_place(
    cx: &Cx,
    env: &Env,
    holder: &PlaceValue,
    depth: u32,
) -> Result<PlaceValue, CoreError> {
    let held = match holder {
        PlaceValue::Cell(level) => env.at_level(*level).cloned(),
        // The content of any other cell is known only through its twin.
        PlaceValue::Val(_) | PlaceValue::Proj(..) | PlaceValue::Index(..) => {
            full_content(cx, env, holder, depth)?
        }
        PlaceValue::Abstract(_) | PlaceValue::Term(_) | PlaceValue::Static => None,
    };
    if let Some(held) = held
        && let Value::Rigid(Head::Memory(operation), spine) = force_at(cx, held, depth)?
        && spine.is_empty()
        && let MemoryHead::Lend(_, target) = &*operation
    {
        return Ok(target.clone());
    }
    Ok(PlaceValue::Val(Rc::new(holder.clone())))
}

/// The position in the environment of the binder an index names.
fn slot(env: &Env, ix: Ix) -> Lvl {
    Lvl(env.len().saturating_sub(1).saturating_sub(ix.0))
}

/// The type `ref T` or `mut T` as a value.
fn lent_value(
    cx: &Cx,
    env: &Env,
    kind: LendKind,
    ty: TermId,
    place: PlaceId,
    depth: u32,
) -> Result<Value, CoreError> {
    let ty = eval_at(cx, env, ty, depth)?;
    let place = eval_place(cx, env, place, depth)?;
    Ok(Value::Lent(kind, Rc::new((ty, place))))
}

/// What a read of the cell at the place gives in an erased position: the
/// value inside `.Init` when the twin of the cell is full, and `None`
/// otherwise. A cell of an array is read out of the twin of the whole array
/// when its index is a closed number, as the prelude's `content_at` would.
fn full_content(
    cx: &Cx,
    env: &Env,
    place: &PlaceValue,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let content = match place {
        PlaceValue::Index(array, index) => {
            let Some(twin) = env.twin(array) else {
                return Ok(None);
            };
            let twin = twin.clone();
            let Some(index) = number_of(cx, index.clone(), depth)? else {
                return Ok(None);
            };
            match nth_item(cx, twin, &index, depth)? {
                Some(content) => content,
                None => return Ok(None),
            }
        }
        _ => match env.twin(place) {
            Some(twin) => twin.clone(),
            None => return Ok(None),
        },
    };
    let content = force_at(cx, content, depth)?;
    let Value::Ctor(id, args) = &content else {
        return Ok(None);
    };
    if cx.signature.builtins().init != Some(*id) {
        return Ok(None);
    }
    // `.Init` holds the parameter of `Content` and then the value.
    Ok(match &args[..] {
        [_, value] => Some(value.clone()),
        _ => None,
    })
}

/// How many `Cons` cells an erased read walks before it gives up and stays
/// stuck.
const MAX_WALK: u32 = 1 << 20;

/// The item at `index` of a `List` value, walking its `Cons` cells, or `None`
/// when the list is not known that far.
fn nth_item(cx: &Cx, list: Value, index: &BigUint, depth: u32) -> Result<Option<Value>, CoreError> {
    let cons = cx.signature.builtins().cons;
    let zero = BigUint::from(0u32);
    let one = BigUint::from(1u32);
    let mut current = list;
    let mut left = index.clone();
    let mut walked: u32 = 0;
    loop {
        // The walk is a loop and not a recursion, so its length is no depth:
        // a read far into a list is a value. A list that is not known within
        // the budget is stuck, which is what a read of it is in a proof.
        if walked >= MAX_WALK {
            return Ok(None);
        }
        walked = walked.saturating_add(1);
        let forced = force_at(cx, current, depth)?;
        let Value::Ctor(id, args) = &forced else {
            return Ok(None);
        };
        if cons != Some(*id) {
            return Ok(None);
        }
        // `Cons` holds the parameter of `List`, then the head and the tail.
        let [_, head, tail] = &args[..] else {
            return Ok(None);
        };
        if left == zero {
            return Ok(Some(head.clone()));
        }
        left -= &one;
        current = tail.clone();
    }
}

/// `[a, b]` as the prelude's list of its elements.
fn list_value(
    cx: &Cx,
    env: &Env,
    elem: TermId,
    items: Range<TermId>,
    depth: u32,
) -> Result<Value, CoreError> {
    let builtins = cx.signature.builtins();
    let (Some(nil), Some(cons)) = (builtins.nil, builtins.cons) else {
        return Err(CoreError::Malformed);
    };
    let elem = eval_at(cx, env, elem, depth)?;
    let items = eval_list(cx, env, cx.store.terms(items).to_vec(), depth)?;
    let mut list = Value::Ctor(nil, Args::from(vec![elem.clone()]));
    for item in items.iter().rev() {
        list = Value::Ctor(cons, Args::from(vec![elem.clone(), item.clone(), list]));
    }
    Ok(list)
}

/// Every term of a list, in order, as one shared run of values.
fn eval_list(cx: &Cx, env: &Env, terms: Vec<TermId>, depth: u32) -> Result<Args, CoreError> {
    let mut values = Vec::with_capacity(terms.len());
    for term in terms {
        values.push(eval_at(cx, env, term, depth)?);
    }
    Ok(Args::from(values))
}

/// A shared run of no values.
fn no_values() -> Args {
    Args::from(Vec::new())
}

/// A global: glued when it has a body and may be unfolded, stuck otherwise.
/// An action is stuck whatever its body: a call of it never reduces (rule 6
/// of `lang.md` 1.3).
pub(crate) fn global_value(cx: &Cx, id: GlobalId) -> Result<Value, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    match (decl.body, decl.unfold) {
        (Some(body), Unfold::Transparent) if !cx.signature.is_action(id) => {
            let work = Lazy::new(move |cx: &Cx, depth| eval_at(cx, &Env::empty(), body, depth));
            Ok(Value::Unfold(UnfoldHead::Global(id), Spine::new(), work))
        }
        _ => Ok(Value::Rigid(Head::Global(id), Spine::new())),
    }
}

/// A local function. A transparent one is glued to its body; an `unbounded`
/// one is rigid and never unfolds (`lang.md` 2.14).
///
/// An unapplied local function is a value: there is nothing to compute until
/// it is called, so `force` stops at one and `apply` is what runs its body.
/// This is what the order of its binders asks for: the body stands under the
/// binders and then the function itself, and no closure can extend
/// an environment with the arguments and then one value more.
fn fix_value(cx: &Cx, id: FixId, env: &Env, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
    if data.unfold == Unfold::Opaque {
        return Ok(Value::Rigid(Head::Fix(id, env.clone()), Spine::new()));
    }
    let made_in = env.clone();
    // A loop of no state is called as soon as it is written (`lang.md` 2.14),
    // so its work is its body. A function waits for `apply`, even one of no
    // parameter (`lang.md` 2.3), and `force` leaves it.
    let work =
        Lazy::new(move |cx: &Cx, depth: u32| apply_fix(cx, id, &made_in, no_values(), depth));
    Ok(Value::Unfold(
        UnfoldHead::Fix(id, env.clone()),
        Spine::new(),
        work,
    ))
}

/// The body of a transparent local function with its arguments. The
/// environment gets the binders and then the function itself, which is index
/// zero in the body.
fn apply_fix(
    cx: &Cx,
    id: FixId,
    made_in: &Env,
    args: Args,
    depth: u32,
) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let data = cx.store.fix_data(id).ok_or(CoreError::BadId)?;
    if cx.store.telescope_len(data.telescope) as usize != args.len() {
        return Err(CoreError::Arity);
    }
    let itself = fix_value(cx, id, made_in, next)?;
    let env = bind_telescope(cx, made_in, data.telescope, &args, next)?.push(itself);
    eval_at(cx, &env, data.body, next)
}

/// True while a glued local function is waiting for its arguments. Forcing it
/// would be calling a function that was not called. Only a loop of no state
/// is called where it is written (`lang.md` 2.14); a function of no parameter
/// waits for its `()` (`lang.md` 2.3).
fn fix_is_waiting(cx: &Cx, id: FixId, spine: &Spine) -> bool {
    let Some(data) = cx.store.fix_data(id) else {
        return false;
    };
    spine.is_empty()
        && (data.kind == FixKind::Function || cx.store.telescope_len(data.telescope) > 0)
}

/// A constructor applied to what it holds. `zero` and `succ` of the builtins
/// make a closed number instead (`lang.md` 2.11); when they are not set, no
/// rule of theirs fires.
///
/// `succ` reads what it holds as a closed number when it is one, so that
/// `succ(pow2_64)` is one step. It runs no call to find out: `succ(add(a1, b))`
/// is the body of `add`, and running the inner call there would unfold
/// `add(2000, b)` into two thousand nested `succ` at once. When what it holds
/// is no number now, the value inside the constructor stays the one that was
/// written, so nothing is unfolded in what a reader sees.
fn ctor_value(cx: &Cx, id: CtorId, args: Args, depth: u32) -> Result<Value, CoreError> {
    let (params, fields) = ctor_arity(cx, id)?;
    // A constructor that was given more than it takes is a term that cannot
    // be: the value of the field after the last one would be anybody's guess.
    if args.len() > params.saturating_add(fields) {
        return Err(CoreError::Malformed);
    }
    let builtins = cx.signature.builtins();
    if builtins.zero == Some(id) && args.is_empty() {
        return Ok(Value::Nat(BigUint::ZERO));
    }
    if builtins.succ == Some(id)
        && let [only] = args.as_ref()
        && let Some(value) = closed_number(cx, only.clone(), depth)?
    {
        return Ok(Value::Nat(nat::add(&value, &BigUint::from(1u32))));
    }
    Ok(Value::Ctor(id, args))
}

/// A value of type `Nat` as the closed number it is now, in binary
/// (`lang.md` 2.11), or `None`.
///
/// It sees through what costs nothing to see through: a solved meta, a local
/// definition, a constant such as `pow2_64`, a `succ` layer, and a call of
/// `add`, `sub`, `half` or `nat` whose arguments are numbers. Any other call
/// is not run. Running it would be counting in unary: the body of `add`
/// gives `succ` of a call of `add`, one layer for each unit of the first
/// argument.
fn closed_number(cx: &Cx, value: Value, depth: u32) -> Result<Option<BigUint>, CoreError> {
    let mut layers = BigUint::ZERO;
    let mut current = value;
    let mut step = depth;
    loop {
        if step >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        step = step.saturating_add(1);
        let builtins = cx.signature.builtins();
        match force_at_with(cx, current, step, Unfolding::No)? {
            Value::Nat(number) => return Ok(Some(nat::add(&number, &layers))),
            Value::Ctor(id, args) if builtins.zero == Some(id) && args.is_empty() => {
                return Ok(Some(layers));
            }
            Value::Ctor(id, args) if builtins.succ == Some(id) => match args.as_ref() {
                [only] => {
                    layers = nat::add(&layers, &BigUint::from(1u32));
                    current = only.clone();
                }
                _ => return Ok(None),
            },
            // A constant takes no argument, so unfolding it runs no call.
            glued @ Value::Unfold(UnfoldHead::Global(_), _, _) if glued_constant(&glued) => {
                current = force_at(cx, glued, step)?;
            }
            Value::Unfold(UnfoldHead::Global(id), spine, _) => {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(None);
                };
                return Ok(match builtin_call(cx, id, args, step)? {
                    Some(Value::Nat(number)) => Some(nat::add(&number, &layers)),
                    _ => None,
                });
            }
            _ => return Ok(None),
        }
    }
}

/// True for a glued global with nothing applied to it.
fn glued_constant(value: &Value) -> bool {
    matches!(value, Value::Unfold(UnfoldHead::Global(_), spine, _) if spine.is_empty())
}

/// An argument of a builtin as a closed number, when it is one: forced, and
/// then read by [`closed_number`], since a forced value may be `succ` of one.
pub(crate) fn number_of(cx: &Cx, value: Value, depth: u32) -> Result<Option<BigUint>, CoreError> {
    let forced = force_at(cx, value, depth)?;
    closed_number(cx, forced, depth)
}

// ---- eliminations ----------------------------------------------------------

/// A function applied to every argument. The arguments are shared, so a
/// caller with a `Vec` writes `Args::from(values)`.
pub fn apply(cx: &Cx, fun: Value, args: Args) -> Result<Value, CoreError> {
    apply_at(cx, fun, args, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn apply_at(cx: &Cx, fun: Value, args: Args, depth: u32) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    cx.spend()?;
    let next = depth.saturating_add(1);
    match fun {
        Value::Lam(closure) => {
            let binders = cx
                .store
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .len();
            // Terms the elaborator made never do this: the surface language
            // has no partial application (`lang.md` 2.3).
            if binders != args.len() {
                return Err(CoreError::Arity);
            }
            let env = bind_telescope(cx, &closure.env, closure.telescope, &args, next)?;
            eval_at(cx, &env, closure.body, next)
        }
        Value::Rigid(head, mut spine) => {
            if args.is_empty() && is_call_already(cx, &head_fix(&head), &spine) {
                return Ok(Value::Rigid(head, spine));
            }
            if spine.is_empty()
                && let Head::Global(id) = &head
                && let Some(value) = builtin_call(cx, *id, &args, next)?
            {
                return Ok(value);
            }
            spine.push(Elim::App(args));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(Elim::App(args));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let fix = match &head {
                UnfoldHead::Fix(id, _) => Some(*id),
                UnfoldHead::Global(_) => None,
            };
            if args.is_empty() && is_call_already(cx, &fix, &spine) {
                return Ok(Value::Unfold(head, spine, work));
            }
            if spine.is_empty()
                && let UnfoldHead::Global(id) = &head
                && let Some(value) = builtin_call(cx, *id, &args, next)?
            {
                return Ok(value);
            }
            // A call that is no term never reduces: it stays the call as it
            // is written, stuck on its head (rule 6 of `lang.md` 1.3).
            if spine.is_empty()
                && let UnfoldHead::Global(id) = &head
                && !arguments_are_known(cx, *id, &args, next)?
            {
                return Ok(Value::Rigid(Head::Global(*id), vec![Elim::App(args)]));
            }
            // A local function runs its body here and not through the value it
            // was: only a call knows what to put under its binders.
            if spine.is_empty()
                && let UnfoldHead::Fix(id, made_in) = &head
            {
                let (id, made_in, waiting) = (*id, made_in.clone(), args.clone());
                let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                    apply_fix(cx, id, &made_in, waiting.clone(), depth)
                });
                spine.push(Elim::App(args));
                return Ok(Value::Unfold(head, spine, glued));
            }
            let waiting = args.clone();
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                apply_at(cx, value, waiting.clone(), depth)
            });
            spine.push(Elim::App(args));
            Ok(Value::Unfold(head, spine, glued))
        }
        Value::Ctor(id, held) => ctor_value(cx, id, joined(&held, &args), next),
        Value::TypeCon(id, held) => Ok(Value::TypeCon(id, joined(&held, &args))),
        other => {
            if args.is_empty() {
                Ok(other)
            } else {
                Err(CoreError::Arity)
            }
        }
    }
}

// ---- what is a term ----------------------------------------------------------

/// Whether a call of a global with these arguments is a term (rule 6 of
/// `lang.md` 1.3): its callee is no action, and every argument that holds a
/// code address is closed and holds no action. A call that is no term never
/// reduces.
///
/// Where what the program holds once does not act
/// (`Signature::resources_act`), an argument that is not closed is taken as
/// it is: only an action it holds makes the call no term.
///
/// An argument is closed when it mentions no variable of the program
/// (`lang.md` 2.15), which [`Cx::hold_in_program`] says of a variable.
pub fn call_is_term(cx: &Cx, id: GlobalId, args: &[Value], depth: u32) -> Result<bool, CoreError> {
    if cx.signature.is_action(id) {
        return Ok(false);
    }
    arguments_are_known(cx, id, args, depth)
}

/// The second half of [`call_is_term`]: what the arguments of a call of a
/// global that is no action hold.
fn arguments_are_known(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<bool, CoreError> {
    Ok(match code_given(cx, id, args, depth)? {
        Code::Closed => true,
        Code::Action => false,
        Code::Open => !cx.signature.resources_act(),
    })
}

/// Whether the value of a binding gives a new value: it runs an action on
/// its way, or it is a call that is no term, of a global or through a
/// function value that is not known (`lang.md` 2.7 and rule 6 of 1.3). Such
/// a binding has no definition. The value is a term of `env`.
pub fn gives_a_new_value(cx: &Cx, env: &Env, value: TermId, depth: u32) -> Result<bool, CoreError> {
    // A form that makes or takes a token gives a new value where it stands,
    // whatever the signature holds (`lang.md` 2.10).
    if let Some(Term::Form(id)) = cx.store.term(value)
        && cx.store.form(id).is_some_and(Form::acts)
    {
        return Ok(true);
    }
    // A call through a variable, or a field of one, is read by the type of
    // its callee, whatever the signature holds.
    if let Some(Term::App(fun, _)) = cx.store.term(value)
        && !matches!(cx.store.term(fun), Some(Term::Global(_) | Term::Ctor(_)))
    {
        let callee = eval_at(cx, env, fun, depth)?;
        let callee = force_at(cx, callee, depth)?;
        if crate::check::action::callee_acts(cx, env, &callee, depth)? {
            return Ok(true);
        }
    }
    let resources_act = cx.signature.resources_act();
    if !resources_act && !cx.signature.has_actions() {
        return Ok(false);
    }
    let acts = |id: GlobalId| cx.signature.is_action(id);
    let runs = crate::check::action::runs_an_action(&cx.store, &cx.signature, &acts, value, depth)?;
    if runs.is_some() {
        return Ok(true);
    }
    let Some(Term::App(fun, args)) = cx.store.term(value) else {
        return Ok(false);
    };
    let called = match cx.store.term(fun).ok_or(CoreError::BadId)? {
        Term::Global(id) => Some(id),
        Term::Ctor(_) => return Ok(false),
        // A field of an instance is the definition the instance holds
        // there (`lang.md` 4.7).
        _ => {
            let callee = eval_at(cx, env, fun, depth)?;
            callee_global(cx, callee, depth)?
        }
    };
    if let Some(id) = called {
        let values = eval_list(cx, env, cx.store.terms(args).to_vec(), depth)?;
        return Ok(!call_is_term(cx, id, &values, depth)?);
    }
    if !resources_act {
        return Ok(false);
    }
    // A variable of the program that is called holds a code address, and
    // which one is not known.
    let callee = eval_at(cx, env, fun, depth)?;
    Ok(match force_at(cx, callee, depth)? {
        Value::Rigid(Head::Var(level), spine) => {
            cx.in_program(level) && spine.iter().all(|elim| matches!(elim, Elim::Proj(..)))
        }
        _ => false,
    })
}

/// The definition a callee is, when it computes to the bare name of one: a
/// field of an instance is the definition the instance was built with
/// (`lang.md` 4.7). The name itself is not unfolded.
pub fn callee_global(cx: &Cx, callee: Value, depth: u32) -> Result<Option<GlobalId>, CoreError> {
    let mut current = callee;
    for step in 0..MAX_DEPTH {
        let at = depth.saturating_add(step);
        current = force_at_with(cx, current, at, Unfolding::No)?;
        match &current {
            Value::Rigid(Head::Global(id), spine) if spine.is_empty() => return Ok(Some(*id)),
            Value::Unfold(UnfoldHead::Global(id), spine, _) if spine.is_empty() => {
                return Ok(Some(*id));
            }
            // A path of fields on a definition: the definition is read.
            Value::Unfold(UnfoldHead::Global(_), spine, work)
                if spine.iter().all(|elim| matches!(elim, Elim::Proj(..))) =>
            {
                current = work.get(cx, at)?;
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// What the arguments of a call of a global hold of code, in the binders
/// that may hold a code address: the worst of them.
pub fn code_given(cx: &Cx, id: GlobalId, args: &[Value], depth: u32) -> Result<Code, CoreError> {
    // With no action to hold, an argument can only fail to be closed.
    if !cx.signature.resources_act() && !cx.signature.has_actions() {
        return Ok(Code::Closed);
    }
    if cx.signature.code_binders(id).is_none() {
        let found = code_binders(cx, id, depth)?;
        cx.signature.keep_code_binders(id, found);
    }
    let Some(flags) = cx.signature.code_binders(id) else {
        return Ok(Code::Closed);
    };
    let mut worst = Code::Closed;
    for (holds, arg) in flags.iter().zip(args) {
        if *holds {
            worst = worst.max(code_in(cx, arg, depth)?);
        }
    }
    Ok(worst)
}

/// Which binders of a global may hold a code address, read off its declared
/// type under fresh variables: a binder in the program whose type is a
/// function type that runs, or holds one (`lang.md` 2.5). A key is closed at
/// every call already (`lang.md` 2.15), so it is not read. A global whose
/// type is no function type has none, and neither has one whose type is of
/// class `0`: a type former, an erased function and a tracked one hold
/// every binder out of the program (`lang.md` 1.2), and a function value
/// held so is closed.
fn code_binders(cx: &Cx, id: GlobalId, depth: u32) -> Result<Vec<bool>, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    let ty = eval_at(cx, &Env::empty(), decl.ty, depth)?;
    let forced = force_at(cx, ty, depth)?;
    let Value::Pi(closure, _) = &forced else {
        return Ok(Vec::new());
    };
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let class = crate::class::class_of(cx, crate::class::Locals::closed(), &forced)?;
    if class == crate::class::Class4::Zero {
        return Ok(vec![false; binders.len()]);
    }
    let vars: Vec<Value> = (0..binders.len())
        .map(|at| Value::var(Lvl(count(at))))
        .collect();
    let opened = open_telescope(cx, closure, &vars, depth)?;
    let mut types: Vec<Value> = Vec::with_capacity(opened.len());
    let mut found = Vec::with_capacity(opened.len());
    for (binder, open) in binders.iter().zip(opened) {
        let in_program = !matches!(binder.written, Written::Ghost | Written::Tracked);
        let holds = in_program
            && !binder.key
            && crate::class::holds_code_address(cx, crate::class::Locals::Types(&types), &open.ty)?;
        found.push(holds);
        types.push(open.ty);
    }
    Ok(found)
}

/// What a value holds of code, the worst last.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Code {
    /// No code address, or ones that are closed and are no actions.
    Closed,
    /// A code address that is not closed: a function value that is not
    /// known.
    Open,
    /// An action.
    Action,
}

/// What a value given for a binder that may hold a code address holds: a
/// definition that is no action, a lambda or a local function whose body
/// runs no action, and a declared function that is no action are closed. A
/// value stuck on a variable of the program, on a new value or on a call of
/// a declared function is a function value that is not known; one stuck on
/// any other variable mentions no variable of the program, and is closed
/// (`lang.md` 2.15). A tuple and a constructor hold what their fields hold.
fn code_in(cx: &Cx, value: &Value, depth: u32) -> Result<Code, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    // A definition that is no action is glued, and an action never is.
    if matches!(value, Value::Unfold(UnfoldHead::Global(_), spine, _) if spine.is_empty()) {
        return Ok(Code::Closed);
    }
    let runs = |body: TermId| -> Result<Code, CoreError> {
        let acts = |id: GlobalId| cx.signature.is_action(id);
        let found =
            crate::check::action::runs_an_action(&cx.store, &cx.signature, &acts, body, next)?;
        Ok(match found {
            Some(_) => Code::Action,
            None => Code::Closed,
        })
    };
    match force_at(cx, value.clone(), next)? {
        // A lambda captures erased variables only (`lang.md` 2.5), so its
        // code is closed.
        Value::Lam(closure) => runs(closure.body),
        Value::Unfold(UnfoldHead::Fix(id, _), spine, _) if spine.is_empty() => {
            runs(cx.store.fix_data(id).ok_or(CoreError::BadId)?.body)
        }
        Value::Rigid(Head::Global(id), spine) if cx.signature.is_action(id) || spine.is_empty() => {
            Ok(match cx.signature.is_action(id) {
                true => Code::Action,
                false => Code::Closed,
            })
        }
        Value::Rigid(Head::Var(level), _) if !cx.in_program(level) => Ok(Code::Closed),
        Value::Rigid(..) => Ok(Code::Open),
        Value::Tuple(_, fields) | Value::Ctor(_, fields) => {
            let mut worst = Code::Closed;
            for field in fields.iter() {
                worst = worst.max(code_in(cx, field, next)?);
            }
            Ok(worst)
        }
        _ => Ok(Code::Closed),
    }
}

/// The local function a stuck head stands for, when it is one.
fn head_fix(head: &Head) -> Option<FixId> {
    match head {
        Head::Fix(id, _) => Some(*id),
        _ => None,
    }
}

/// True when a loop of no state stands with nothing applied: it is called
/// where it is written (`lang.md` 2.14), so the value is already the call and
/// one more `()` adds nothing. Every other head applied to no argument,
/// a local function of no parameter among them, is a call of a function of no
/// parameter (`lang.md` 2.3), and its body runs.
fn is_call_already(cx: &Cx, fix: &Option<FixId>, spine: &Spine) -> bool {
    let Some(id) = fix else {
        return false;
    };
    spine.is_empty()
        && cx.store.fix_data(*id).is_some_and(|data| {
            data.kind == FixKind::Loop && cx.store.telescope_len(data.telescope) == 0
        })
}

/// The value of a stuck call of one of those globals, when its arguments are
/// closed numbers now, with the eliminations that wait on it.
///
/// Only the first application is the call: what follows it stands on the
/// value the rule gives, as a `match` on `half(nat(n))` does, and the caller
/// runs it on that value.
fn numbers_now(
    cx: &Cx,
    id: GlobalId,
    spine: &Spine,
    depth: u32,
) -> Result<Option<(Value, Spine)>, CoreError> {
    let Some((Elim::App(args), rest)) = spine.split_first() else {
        return Ok(None);
    };
    let Some(value) = builtin_call(cx, id, args, depth)? else {
        return Ok(None);
    };
    Ok(Some((value, rest.to_vec())))
}

/// The value of a call of a global the checker knows, when a rule of
/// `lang.md` 2.11 or an equation of 2.15 fires on these arguments. The strict
/// evaluator of `const` asks this before it looks at a body.
pub fn reduce_builtin(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    builtin_call(cx, id, args, depth)
}

/// The rules of `lang.md` 2.11 for the globals the checker knows: on closed
/// numbers they compute in binary.
/// `part_sum`, `part_half` and `part_of` of `memory.lus` compute on the
/// literals of `Part` the same way (`lang.md` 2.10).
///
/// The arguments are forced first, because `sub(pow2_64, 1)` has a glued
/// global as its first argument and counting it down in unary would be `2^64`
/// steps. When a forced argument is no number, no rule fires and the caller
/// unfolds the call as it would any other, with the arguments as they were
/// written. When a builtin is not set, none of its rules fire.
fn builtin_call(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let builtins = cx.signature.builtins();
    let two = |cx: &Cx| -> Result<Option<(BigUint, BigUint)>, CoreError> {
        let [left, right] = args else {
            return Ok(None);
        };
        let Some(left) = number_of(cx, left.clone(), depth)? else {
            return Ok(None);
        };
        Ok(number_of(cx, right.clone(), depth)?.map(|right| (left, right)))
    };
    if builtins.add == Some(id) {
        return Ok(two(cx)?.map(|(left, right)| Value::Nat(nat::add(&left, &right))));
    }
    if builtins.sub == Some(id) {
        return Ok(two(cx)?.map(|(left, right)| Value::Nat(nat::sub(&left, &right))));
    }
    if builtins.half == Some(id) {
        let [only] = args else {
            return Ok(None);
        };
        return Ok(number_of(cx, only.clone(), depth)?.map(|value| Value::Nat(nat::half(&value))));
    }
    if builtins.pow2 == Some(id) {
        let [only] = args else {
            return Ok(None);
        };
        return Ok(number_of(cx, only.clone(), depth)?
            .and_then(|width| nat::pow2(&width))
            .map(Value::Nat));
    }
    // `nat(x)` and `int(x)` of a literal are that literal as a `Nat` and as
    // an `Int` (`lang.md` 2.11). The literal is the last argument: the keys
    // of its type come before it, and it carries them itself.
    if builtins.nat_of_u64 == Some(id) || builtins.int_of == Some(id) {
        let Some(last) = args.last() else {
            return Ok(None);
        };
        let forced = force_at(cx, last.clone(), depth)?;
        let Some((ty, bits)) = literal_of(&forced) else {
            return Ok(None);
        };
        let (negative, magnitude) = ty.number_of(bits);
        if builtins.nat_of_u64 == Some(id) {
            return Ok(match ty.sign {
                crate::integer::Sign::Unsigned => Some(Value::Nat(BigUint::from(magnitude))),
                crate::integer::Sign::Signed => None,
            });
        }
        // Every integer has one spelling: `.NonNeg(n)`, and `.Neg(n - 1)`
        // for `-n`.
        let (Some(non_neg), Some(neg)) = (builtins.non_neg, builtins.neg) else {
            return Ok(None);
        };
        let (ctor, field) = match negative {
            true => (neg, magnitude.saturating_sub(1)),
            false => (non_neg, magnitude),
        };
        let field = Value::Nat(BigUint::from(field));
        return Ok(Some(Value::Ctor(ctor, Args::from(vec![field]))));
    }
    if builtins.part_sum == Some(id) || builtins.part_of == Some(id) {
        let [left, right] = args else {
            return Ok(None);
        };
        let Some(left) = part_literal(cx, left, depth)? else {
            return Ok(None);
        };
        let Some(right) = part_literal(cx, right, depth)? else {
            return Ok(None);
        };
        let part = match builtins.part_sum == Some(id) {
            true => left.add(&right),
            false => left.times(&right),
        };
        return Ok(Some(form_value(FormValue::Part(part))));
    }
    if builtins.part_half == Some(id) {
        let [only] = args else {
            return Ok(None);
        };
        let half = Rational::new(1u32.into(), 2u32.into()).ok_or(CoreError::Malformed)?;
        return Ok(part_literal(cx, only, depth)?
            .map(|part| form_value(FormValue::Part(part.times(&half)))));
    }
    machine_call(cx, id, args, depth)
}

/// A value as a part literal, when it is one now (`lang.md` 2.10): the
/// functions of parts compute on literals, as those of `Nat` do on closed
/// numbers, and a sum, a half and a product of parts above zero is a part
/// above zero.
pub(crate) fn part_literal(
    cx: &Cx,
    value: &Value,
    depth: u32,
) -> Result<Option<Rational>, CoreError> {
    Ok(match force_at(cx, value.clone(), depth)? {
        Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &*form {
            FormValue::Part(part) => Some(part.clone()),
            _ => None,
        },
        _ => None,
    })
}

// ---- the equations of the machine externs ----------------------------------

/// The equations of `lang.md` 2.15: an extern of `machine.lus` applied to
/// literals is the value its type names. `add_u64(4000, 96, p)` is
/// `(4096, .Refl)`, `lt_u64(3, 4)` is `.Yes` of a proof, and
/// `add_u64_checked` is `.Ok` of the sum when it fits and `.Error` of the
/// refutation when not.
///
/// A proof the equation gives and no term holds is the decided hole of
/// [`Equations`](crate::signature::Equations) applied to the literals. When an
/// argument is no literal, or a type the rule needs is not the one
/// `machine.lus` declares, no rule fires and the call stays stuck.
fn machine_call(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let builtins = cx.signature.builtins();
    let is = |slot: Option<GlobalId>| slot == Some(id);
    let operation = Operation::ALL
        .into_iter()
        .zip(builtins.operations)
        .find(|(_, slot)| is(*slot));
    if let Some((operation, _)) = operation {
        return operation_call(cx, id, operation, args, depth);
    }
    let at = |slots: &[Option<GlobalId>]| slots.iter().position(|slot| is(*slot));
    if let Some(form) = at(&builtins.wrapping) {
        return wrapping_call(cx, id, form, args, depth);
    }
    if let Some(form) = at(&builtins.checked) {
        return checked_call(cx, id, form, args, depth);
    }
    if let Some(form) = at(&builtins.conversions) {
        return conversion_call(cx, id, form, args, depth);
    }
    if !(is(builtins.add_u64)
        || is(builtins.sub_u64)
        || is(builtins.half_u64)
        || is(builtins.succ_u64)
        || is(builtins.lt_u64)
        || is(builtins.eq_u64)
        || is(builtins.add_u64_checked))
    {
        return Ok(None);
    }
    // Every rule reads its first one or two arguments as literals; a proof
    // argument after them is never read.
    let first = match args.first() {
        Some(value) => literal(cx, value, depth)?,
        None => None,
    };
    let second = match args.get(1) {
        Some(value) => literal(cx, value, depth)?,
        None => None,
    };
    let equations = builtins.equations;
    if is(builtins.half_u64) {
        let Some(x) = first else {
            return Ok(None);
        };
        return with_equality(cx, id, args, x / 2, depth);
    }
    if is(builtins.succ_u64) {
        let Some(sum) = first.and_then(|x| x.checked_add(1)) else {
            return Ok(None);
        };
        return with_equality(cx, id, args, sum, depth);
    }
    let (Some(a), Some(b)) = (first, second) else {
        return Ok(None);
    };
    if is(builtins.add_u64) {
        let Some(sum) = a.checked_add(b) else {
            return Ok(None);
        };
        return with_equality(cx, id, args, sum, depth);
    }
    if is(builtins.sub_u64) {
        let Some(diff) = a.checked_sub(b) else {
            return Ok(None);
        };
        return with_equality(cx, id, args, diff, depth);
    }
    if is(builtins.lt_u64) {
        let proof = if a < b {
            Proof::Held(equations.lt_yes)
        } else {
            Proof::Refuted(equations.lt_no)
        };
        return decision(cx, id, args, proof, depth);
    }
    if is(builtins.eq_u64) {
        let proof = if a == b {
            Proof::Same
        } else {
            Proof::Refuted(equations.eq_no)
        };
        return decision(cx, id, args, proof, depth);
    }
    checked_sum(cx, id, args, a.checked_add(b), depth)
}

/// The equation of an operation an operator stands for, at the type of its
/// operands (`lang.md` 2.11 and 2.12): on two literals of one integer type
/// it is the value the operation gives, with `.Refl` for its equation, or
/// the side of the `Dec` a comparison decides.
///
/// The arguments are the sign, the width, the two operands, and then what
/// the operation owes, which is never read. Where what is owed does not
/// hold, a result that does not fit, a divisor that is zero, a count that
/// is not below the width, no rule fires and the call stays stuck.
fn operation_call(
    cx: &Cx,
    id: GlobalId,
    operation: Operation,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    let (x, y) = (number(ty, a_bits), number(ty, b_bits));
    let equations = cx.signature.builtins().equations;
    let bits = match operation {
        Operation::Lt => {
            let proof = match x < y {
                true => Proof::Held(equations.lt_yes),
                false => Proof::Refuted(equations.lt_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        Operation::Eq => {
            let proof = match x == y {
                true => Proof::Same,
                false => Proof::Refuted(equations.eq_no),
            };
            return decision(cx, id, args, proof, depth);
        }
        operation => exact(ty, operation, a_bits, b_bits),
    };
    let Some(bits) = bits else {
        return Ok(None);
    };
    let value = literal_value(ty, bits);
    let ty = result_type(cx, id, args, depth)?;
    pair_with_refl(cx, &ty, value, depth)
}

/// The two operands of an operation of `machine.lus`, after its sign and its
/// width, when both are literals of one integer type: the type and the bits
/// of each.
fn two_literals(
    cx: &Cx,
    args: &[Value],
    depth: u32,
) -> Result<Option<(IntegerType, u64, u64)>, CoreError> {
    let (Some(a), Some(b)) = (args.get(2), args.get(3)) else {
        return Ok(None);
    };
    let a = force_at(cx, a.clone(), depth)?;
    let b = force_at(cx, b.clone(), depth)?;
    let (Some((ty, a_bits)), Some((other, b_bits))) = (literal_of(&a), literal_of(&b)) else {
        return Ok(None);
    };
    Ok((ty == other).then_some((ty, a_bits, b_bits)))
}

/// The number a literal of the type with these bits is.
fn number(ty: IntegerType, bits: u64) -> i128 {
    let (negative, magnitude) = ty.number_of(bits);
    match negative {
        true => -i128::from(magnitude),
        false => i128::from(magnitude),
    }
}

/// The bits of every width of the type, set.
fn mask_of(ty: IntegerType) -> u64 {
    match ty.width {
        Width::W64 => u64::MAX,
        width => (1u64 << width.bits()) - 1,
    }
}

/// A literal of the type with these bits, as a value.
fn literal_value(ty: IntegerType, bits: u64) -> Value {
    match ty == IntegerType::U64 {
        true => Value::U64(bits),
        false => Value::Integer(ty, bits),
    }
}

/// What an operation that gives an integer gives on two literals of the
/// type, as bits, where what it owes holds (`lang.md` 2.12). `None` where it
/// does not: a result that does not fit, a divisor that is zero, a count that
/// is not below the width. A comparison gives no integer.
fn exact(ty: IntegerType, operation: Operation, a_bits: u64, b_bits: u64) -> Option<u64> {
    let (x, y) = (number(ty, a_bits), number(ty, b_bits));
    // A number as a literal of the type, when the type holds it.
    let fitted = |value: Option<i128>| -> Option<u64> {
        let value = value?;
        let magnitude = BigUint::from(value.unsigned_abs());
        ty.bits_of(value < 0, &magnitude)
    };
    // The count of a shift, when it is not below zero and is below the
    // width.
    let count = u32::try_from(y).ok().filter(|by| *by < ty.width.bits());
    match operation {
        Operation::Lt | Operation::Eq => None,
        Operation::Add => fitted(x.checked_add(y)),
        Operation::Sub => fitted(x.checked_sub(y)),
        Operation::Mul => fitted(x.checked_mul(y)),
        // The division of the machine: the quotient is rounded towards
        // zero, and the remainder has the sign of the dividend. The lowest
        // value by `-1` has no quotient in the type.
        Operation::Div => fitted(x.checked_div(y)),
        Operation::Rem => match fitted(x.checked_div(y)) {
            Some(_) => fitted(x.checked_rem(y)),
            None => None,
        },
        Operation::And => Some(a_bits & b_bits),
        Operation::Or => Some(a_bits | b_bits),
        Operation::Xor => Some(a_bits ^ b_bits),
        // The bits a shift left pushes past the width are lost.
        Operation::Shl => count.map(|by| (a_bits << by) & mask_of(ty)),
        // A shift right is the quotient by `pow2` of the count, rounded
        // down, which keeps the sign.
        Operation::Shr => count.and_then(|by| fitted(Some(x >> by))),
    }
}

/// True when an operation an operator stands for has no value on its two
/// operands because what it owes does not hold of them: both are literals of
/// one type, and the result does not fit, the divisor is zero or the count
/// is not below the width (`lang.md` 2.12). A conversion is the same on its
/// one operand, a literal the target does not hold.
pub fn owes_what_fails(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    depth: u32,
) -> Result<bool, CoreError> {
    let builtins = cx.signature.builtins();
    let operation = Operation::ALL
        .into_iter()
        .zip(builtins.operations)
        .find(|(_, slot)| *slot == Some(id));
    if let Some((operation, _)) = operation {
        if matches!(operation, Operation::Lt | Operation::Eq) {
            return Ok(false);
        }
        let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
            return Ok(false);
        };
        return Ok(exact(ty, operation, a_bits, b_bits).is_none());
    }
    if builtins.conversions.first().copied().flatten() == Some(id) {
        return Ok(matches!(converted(cx, args, depth)?, Some((_, None))));
    }
    Ok(false)
}

/// The equation of a wrapping form (`lang.md` 2.11): on two literals of one
/// integer type it is the value modulo `pow2` of the width, with `.Refl` for
/// its equation. `form` is its place among `add_wrap`, `sub_wrap` and
/// `mul_wrap`.
fn wrapping_call(
    cx: &Cx,
    id: GlobalId,
    form: usize,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    // The bits of a number below zero are its two's complement, so the low
    // bits of the result on the bits are the result modulo the width, on
    // either sign.
    let bits = match form {
        0 => a_bits.wrapping_add(b_bits),
        1 => a_bits.wrapping_sub(b_bits),
        _ => a_bits.wrapping_mul(b_bits),
    } & mask_of(ty);
    let result = result_type(cx, id, args, depth)?;
    pair_with_refl(cx, &result, literal_value(ty, bits), depth)
}

/// The equation of a checked form (`lang.md` 2.11): on two literals of one
/// integer type it is `.Ok` of what its operator gives where what the
/// operator owes holds, and `.Error` of the refutation where it does not.
/// `form` is its place among the seven of `Builtins::checked`.
fn checked_call(
    cx: &Cx,
    id: GlobalId,
    form: usize,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    const OPERATIONS: [Operation; 7] = [
        Operation::Add,
        Operation::Sub,
        Operation::Mul,
        Operation::Div,
        Operation::Rem,
        Operation::Shl,
        Operation::Shr,
    ];
    let Some(operation) = OPERATIONS.get(form).copied() else {
        return Ok(None);
    };
    let Some((ty, a_bits, b_bits)) = two_literals(cx, args, depth)? else {
        return Ok(None);
    };
    let result = result_type(cx, id, args, depth)?;
    let Some((ok, error, applied)) = two_ctors(cx, &result) else {
        return Ok(None);
    };
    let [held, reason] = applied.as_ref() else {
        return Ok(None);
    };
    let (ctor, field) = match exact(ty, operation, a_bits, b_bits) {
        Some(bits) => (
            ok,
            pair_with_refl(cx, held, literal_value(ty, bits), depth)?,
        ),
        None => {
            let misses = cx.signature.builtins().equations.misses;
            (
                error,
                decided_proof(misses.get(form).copied().flatten(), args),
            )
        }
    };
    let Some(field) = field else {
        return Ok(None);
    };
    Ok(Some(Value::Ctor(
        ctor,
        Args::from(vec![held.clone(), reason.clone(), field]),
    )))
}

/// The operand of a conversion that is a literal, read at the target the
/// call names: the target, and the bits of the same number there when the
/// target holds it. `None` when the operand is no literal or the target is
/// not closed. The arguments are the sign and the width of the source, those
/// of the target, and the operand.
fn converted(
    cx: &Cx,
    args: &[Value],
    depth: u32,
) -> Result<Option<(IntegerType, Option<u64>)>, CoreError> {
    let (Some(sign), Some(width), Some(x)) = (args.get(2), args.get(3), args.get(4)) else {
        return Ok(None);
    };
    let (Some(sign), Some(width)) = (
        crate::integer::sign_at(cx, sign, depth)?,
        crate::integer::width_at(cx, width, depth)?,
    ) else {
        return Ok(None);
    };
    let target = IntegerType { sign, width };
    let x = force_at(cx, x.clone(), depth)?;
    let Some((source, bits)) = literal_of(&x) else {
        return Ok(None);
    };
    let (negative, magnitude) = source.number_of(bits);
    Ok(Some((
        target,
        target.bits_of(negative, &BigUint::from(magnitude)),
    )))
}

/// The equation of a conversion (`lang.md` 2.11), on a literal and a closed
/// target. `convert` is the same number at the target where the target holds
/// it, and stays stuck where it does not; `convert_checked` is `.Some` of it
/// or `.None`; `convert_wrap` is the bits of the source, extended by its sign
/// and cut to the width of the target. `form` is its place among the three.
fn conversion_call(
    cx: &Cx,
    id: GlobalId,
    form: usize,
    args: &[Value],
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Some((target, kept)) = converted(cx, args, depth)? else {
        return Ok(None);
    };
    let result = result_type(cx, id, args, depth)?;
    match form {
        0 => match kept {
            Some(bits) => pair_with_refl(cx, &result, literal_value(target, bits), depth),
            None => Ok(None),
        },
        1 => {
            // `Option` declares `.None` and then `.Some`.
            let Some((none, some, applied)) = two_ctors(cx, &result) else {
                return Ok(None);
            };
            let [held] = applied.as_ref() else {
                return Ok(None);
            };
            match kept {
                Some(bits) => {
                    let Some(pair) = pair_with_refl(cx, held, literal_value(target, bits), depth)?
                    else {
                        return Ok(None);
                    };
                    Ok(Some(Value::Ctor(
                        some,
                        Args::from(vec![held.clone(), pair]),
                    )))
                }
                None => Ok(Some(Value::Ctor(none, Args::from(vec![held.clone()])))),
            }
        }
        _ => {
            let Some(x) = args.get(4) else {
                return Ok(None);
            };
            let x = force_at(cx, x.clone(), depth)?;
            let Some((source, bits)) = literal_of(&x) else {
                return Ok(None);
            };
            // The two's complement of the number at 64 bits is its bits
            // extended by the sign of the source.
            let (negative, magnitude) = source.number_of(bits);
            let extended = match negative {
                true => magnitude.wrapping_neg(),
                false => magnitude,
            };
            let bits = extended & mask_of(target);
            pair_with_refl(cx, &result, literal_value(target, bits), depth)
        }
    }
}

/// What a `Dec` of an equation holds.
enum Proof {
    /// `.Yes` of the decided hole applied to the literals.
    Held(Option<DecidedId>),
    /// `.Yes(.Refl)`: the proposition is an equality of two equal literals.
    Same,
    /// `.No` of the decided hole applied to the literals.
    Refuted(Option<DecidedId>),
}

/// A value as a machine integer literal, when it is one now.
fn literal(cx: &Cx, value: &Value, depth: u32) -> Result<Option<u64>, CoreError> {
    Ok(match force_at(cx, value.clone(), depth)? {
        Value::U64(number) => Some(number),
        _ => None,
    })
}

/// The result type of a global applied to these arguments, as its declared
/// type says, forced.
fn result_type(cx: &Cx, id: GlobalId, args: &[Value], depth: u32) -> Result<Value, CoreError> {
    let decl = cx.signature.global(id).ok_or(CoreError::BadId)?;
    let ty = force_at(cx, eval_at(cx, &Env::empty(), decl.ty, depth)?, depth)?;
    let Value::Pi(closure, _) = ty else {
        return Err(CoreError::Malformed);
    };
    let result = close_body(cx, &closure, args, depth)?;
    force_at(cx, result, depth)
}

/// A proof of the decided hole `id` of an equation at these arguments.
fn decided_proof(id: Option<DecidedId>, args: &[Value]) -> Option<Value> {
    let id = id?;
    Some(Value::Rigid(
        Head::Decided(id),
        vec![Elim::App(Args::from(args.to_vec()))],
    ))
}

/// `.Refl` of an equality type, when the type is `Eq` of the prelude.
pub(crate) fn refl_of(cx: &Cx, ty: &Value, depth: u32) -> Result<Option<Value>, CoreError> {
    let builtins = cx.signature.builtins();
    let Value::TypeCon(id, applied) = force_at(cx, ty.clone(), depth)? else {
        return Ok(None);
    };
    if builtins.eq != Some(id) {
        return Ok(None);
    }
    let decl = cx.signature.type_con(id).ok_or(CoreError::BadId)?;
    let Some(&refl) = decl.ctors.first() else {
        return Ok(None);
    };
    let params = cx.store.telescope_len(decl.params) as usize;
    let held: Vec<Value> = applied.iter().take(params).cloned().collect();
    if held.len() != params {
        return Ok(None);
    }
    Ok(Some(Value::Ctor(refl, Args::from(held))))
}

/// A pair of a value and the `.Refl` its second field asks for, of this tuple
/// type: `(sum, .Refl)` of `(sum: u64, eq: Eq(nat(sum), ...))`. The equality
/// holds by computation once the value is a literal, which is what the
/// equation says.
fn pair_with_refl(
    cx: &Cx,
    ty: &Value,
    value: Value,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Value::TupleTy(closure, _) = force_at(cx, ty.clone(), depth)? else {
        return Ok(None);
    };
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    let [_, second] = binders else {
        return Ok(None);
    };
    // `.Refl` holds the parameters of `Eq` and never its index, the other
    // side of the equation, so the index is not computed: a `const` pays it
    // at every turn of a loop that adds (`lang.md` 2.15). The head is read
    // as a value, since a module may name `Eq` through a path.
    if let Some(Term::App(head, args)) = cx.store.term(second.ty)
        && second.default.is_none()
        && second.twin_of.is_none()
    {
        let env = closure.env.push(value.clone());
        if let Value::TypeCon(id, applied) = force_at(cx, eval_at(cx, &env, head, depth)?, depth)?
            && applied.is_empty()
            && cx.signature.builtins().eq == Some(id)
        {
            let decl = cx.signature.type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store.telescope_len(decl.params) as usize;
            if let (Some(&refl), Some(written)) =
                (decl.ctors.first(), cx.store.terms(args).get(..params))
            {
                let held = written
                    .iter()
                    .map(|&param| eval_at(cx, &env, param, depth))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(Some(Value::Tuple(
                    Lazy::ready(ty.clone()),
                    Args::from(vec![value, Value::Ctor(refl, Args::from(held))]),
                )));
            }
        }
    }
    // The second value is never read: no binder stands under the last one.
    let opened = open_telescope(cx, &closure, &[value.clone(), Value::U64(0)], depth)?;
    let Some(second) = opened.get(1) else {
        return Ok(None);
    };
    let Some(refl) = refl_of(cx, &second.ty, depth)? else {
        return Ok(None);
    };
    Ok(Some(Value::Tuple(
        Lazy::ready(ty.clone()),
        Args::from(vec![value, refl]),
    )))
}

/// `(value, .Refl)` of the result type of the extern at these arguments.
fn with_equality(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    value: u64,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let ty = result_type(cx, id, args, depth)?;
    pair_with_refl(cx, &ty, Value::U64(value), depth)
}

/// The two constructors of a type of two, in declaration order, with the
/// arguments of the type: `Dec` and `Result` of the prelude.
fn two_ctors(cx: &Cx, ty: &Value) -> Option<(CtorId, CtorId, Args)> {
    let Value::TypeCon(id, applied) = ty else {
        return None;
    };
    let decl = cx.signature.type_con(*id)?;
    match decl.ctors.as_slice() {
        [first, second] => Some((*first, *second, applied.clone())),
        _ => None,
    }
}

/// `.Yes` or `.No` of the `Dec` the extern returns.
fn decision(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    proof: Proof,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let ty = result_type(cx, id, args, depth)?;
    let Some((yes, no, applied)) = two_ctors(cx, &ty) else {
        return Ok(None);
    };
    let Some(proposition) = applied.first().cloned() else {
        return Ok(None);
    };
    let (ctor, field) = match proof {
        Proof::Held(hole) => (yes, decided_proof(hole, args)),
        Proof::Same => (yes, refl_of(cx, &proposition, depth)?),
        Proof::Refuted(hole) => (no, decided_proof(hole, args)),
    };
    let Some(field) = field else {
        return Ok(None);
    };
    Ok(Some(Value::Ctor(
        ctor,
        Args::from(vec![proposition, field]),
    )))
}

/// `.Ok((sum, .Refl))` when the sum fits and `.Error` of the refutation when
/// it does not, of the `Result` `add_u64_checked` returns.
fn checked_sum(
    cx: &Cx,
    id: GlobalId,
    args: &[Value],
    sum: Option<u64>,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let ty = result_type(cx, id, args, depth)?;
    let Some((ok, error, applied)) = two_ctors(cx, &ty) else {
        return Ok(None);
    };
    let [held, reason] = applied.as_ref() else {
        return Ok(None);
    };
    let (ctor, field) = match sum {
        Some(sum) => (ok, pair_with_refl(cx, held, Value::U64(sum), depth)?),
        None => (
            error,
            decided_proof(cx.signature.builtins().equations.no_room, args),
        ),
    };
    let Some(field) = field else {
        return Ok(None);
    };
    Ok(Some(Value::Ctor(
        ctor,
        Args::from(vec![held.clone(), reason.clone(), field]),
    )))
}

/// One field of a tuple or of a one-constructor value, by its number. The name
/// rides along so that a stuck projection can be written back out.
pub fn project(cx: &Cx, value: Value, field: u32, name: Name) -> Result<Value, CoreError> {
    project_at(cx, value, field, name, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn project_at(
    cx: &Cx,
    value: Value,
    field: u32,
    name: Name,
    depth: u32,
) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    match value {
        Value::Tuple(_, fields) => at(&fields, field as usize),
        Value::Ctor(id, args) => {
            // The parameters of the type come before the fields.
            let (params, _) = ctor_arity(cx, id)?;
            at(&args, params.saturating_add(field as usize))
        }
        Value::Rigid(head, mut spine) => {
            spine.push(Elim::Proj(field, name));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(Elim::Proj(field, name));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                project_at(cx, value, field, name, depth)
            });
            spine.push(Elim::Proj(field, name));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A projection of anything else is a term that cannot be: `Proj` is
        // for a tuple and for a type with one constructor (2.10).
        _ => Err(CoreError::Malformed),
    }
}

/// How many parameters the type of this constructor takes, and how many
/// fields the constructor itself takes. A constructor whose type the signature
/// does not hold is a bad id and not a constructor of no parameters.
fn ctor_arity(cx: &Cx, id: CtorId) -> Result<(usize, usize), CoreError> {
    let decl = cx.signature.ctor(id).ok_or(CoreError::BadId)?;
    let owner = cx
        .signature
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?;
    let params = cx.store.telescope_len(owner.params) as usize;
    let fields = cx.store.telescope_len(decl.fields) as usize;
    Ok((params, fields))
}

/// The value at a place of a list, which a well typed term always holds. A
/// field number past the end is a term that cannot be.
fn at(values: &[Value], place: usize) -> Result<Value, CoreError> {
    values.get(place).cloned().ok_or(CoreError::Malformed)
}

/// Two runs of values, one after the other.
fn joined(first: &[Value], second: &[Value]) -> Args {
    let mut all = Vec::with_capacity(first.len().saturating_add(second.len()));
    all.extend(first.iter().cloned());
    all.extend(second.iter().cloned());
    Args::from(all)
}

/// What a `match` does when its scrutinee arrives. A scrutinee that is stuck
/// puts the `match` on its spine and leaves every branch unevaluated.
pub fn match_value(
    cx: &Cx,
    scrutinee: Value,
    id: MatchId,
    env: Env,
    depth: u32,
) -> Result<Value, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = depth.saturating_add(1);
    let data = cx.store.match_data(id).ok_or(CoreError::BadId)?;
    match scrutinee {
        Value::Ctor(ctor, args) => {
            let (params, fields) = ctor_arity(cx, ctor)?;
            // A constructor that does not hold every field yet cannot be taken
            // apart: the branch binds the fields its declaration names.
            if args.len() != params.saturating_add(fields) {
                return Err(CoreError::Malformed);
            }
            let bound: Vec<Value> = args.iter().skip(params).cloned().collect();
            let binders = cx.signature.ctor(ctor).map(|decl| decl.fields);
            take_branch(cx, &data, Some(ctor), bound, binders, &env, next)
        }
        // A closed number is `zero` or `succ` of the number before it.
        Value::Nat(value) => {
            let builtins = cx.signature.builtins();
            let (ctor, fields) = match nat::pred(&value) {
                None => (builtins.zero, Vec::new()),
                Some(before) => (builtins.succ, vec![Value::Nat(before)]),
            };
            match ctor {
                Some(ctor) => take_branch(cx, &data, Some(ctor), fields, None, &env, next),
                // With no `zero` and `succ` nothing says which branch of a
                // number is which, but a catch-all takes them all.
                None => match data.default {
                    Some(body) => eval_at(cx, &env, body, next),
                    None => Err(CoreError::Malformed),
                },
            }
        }
        // A tuple has one branch, which binds every field.
        Value::Tuple(ty, fields) => {
            let binders = tuple_binders(cx, &ty, next);
            take_branch(cx, &data, None, fields.to_vec(), binders, &env, next)
        }
        Value::Rigid(head, mut spine) => {
            spine.push(Elim::Match(id, env));
            Ok(Value::Rigid(head, spine))
        }
        Value::Flex(meta, mut spine) => {
            spine.push(Elim::Match(id, env));
            Ok(Value::Flex(meta, spine))
        }
        Value::Unfold(head, mut spine, work) => {
            let waiting = env.clone();
            let glued = Lazy::new(move |cx: &Cx, depth: u32| {
                let value = work.get(cx, depth)?;
                match_value(cx, value, id, waiting.clone(), depth)
            });
            spine.push(Elim::Match(id, env));
            Ok(Value::Unfold(head, spine, glued))
        }
        // A `match` on a function or on a sort is a term that cannot be.
        _ => Err(CoreError::Malformed),
    }
}

/// The branch of this constructor, or the catch-all when it has none. The body
/// stands under the fields of the constructor, not under the parameters of its
/// type.
fn take_branch(
    cx: &Cx,
    data: &MatchData,
    ctor: Option<CtorId>,
    fields: Vec<Value>,
    binders: Option<TelescopeId>,
    env: &Env,
    depth: u32,
) -> Result<Value, CoreError> {
    let branches: Vec<BranchData> = cx.store.branches(data.branches).to_vec();
    match branches.iter().find(|branch| branch.ctor == ctor) {
        // The body stands under the fields and then the hypotheses of its
        // branch (`lang.md` 2.6).
        Some(branch) => {
            let env = bind_fields(cx, env, binders, &fields, depth)?;
            let env = branch_proofs(cx, &env, branch.hypotheses, depth)?;
            eval_at(cx, &env, branch.body, depth)
        }
        // A catch-all stands under no binder: its name is the scrutinee.
        None => match data.default {
            Some(body) => eval_at(cx, env, body, depth),
            // A constructor with no branch and no catch-all: index
            // unification said it cannot fit, and here it is.
            None => Err(CoreError::Malformed),
        },
    }
}

/// The binders a tuple's fields were declared with, read off the type the
/// tuple carries. A type that does not evaluate to a tuple type says nothing
/// of twins, and the fields are then plain values.
fn tuple_binders(cx: &Cx, ty: &Lazy<Value>, depth: u32) -> Option<TelescopeId> {
    let ty = ty.get(cx, depth).ok()?;
    match force_at(cx, ty, depth).ok()? {
        Value::TupleTy(closure, _) => Some(closure.telescope),
        _ => None,
    }
}

/// The binders a branch of this constructor binds its fields with, or none
/// for the branch of a tuple, whose type a stuck `match` does not have.
pub(crate) fn ctor_binders(cx: &Cx, ctor: Option<CtorId>) -> Option<TelescopeId> {
    cx.signature.ctor(ctor?).map(|decl| decl.fields)
}

/// `env` with the fields of a branch pushed, each a twin of its place when its
/// binder in the declaration is one, so that a field bound by a pattern is
/// what it is bound as by a call (`lang.md` 2.10). A place is read under the
/// fields before its own; one that reaches past them names a variable of the
/// declaration's scope, which the branch does not have, and its field is
/// then a plain value.
pub(crate) fn bind_fields(
    cx: &Cx,
    env: &Env,
    binders: Option<TelescopeId>,
    fields: &[Value],
    depth: u32,
) -> Result<Env, CoreError> {
    let declared = match binders {
        Some(telescope) => cx.store.telescope(telescope).ok_or(CoreError::BadId)?,
        None => &[],
    };
    if declared.iter().all(|binder| binder.twin_of.is_none()) {
        return Ok(env.extend(fields.iter().cloned()));
    }
    let mut inner = env.clone();
    for (position, value) in fields.iter().enumerate() {
        let twin_of = declared
            .get(position)
            .and_then(|binder| binder.twin_of)
            .filter(|place| place_reaches_within(cx, *place, position));
        inner = bind(cx, &inner, value.clone(), twin_of, depth)?;
    }
    Ok(inner)
}

/// True when the variable at the root of the place is one of the last
/// `within` binders.
fn place_reaches_within(cx: &Cx, place: Place, within: usize) -> bool {
    let mut current = place;
    // A place is a finite path in the store; the bound stops a malformed one
    // that loops back on itself.
    for _ in 0..MAX_DEPTH {
        match current {
            Place::Cell(ix) | Place::Abstract(ix) => return (ix.0 as usize) < within,
            // Neither stands on a binder of a declaration: a field's twin is
            // the content of a cell, and these name none.
            Place::Term(_) | Place::Static => return false,
            Place::Val(inner) | Place::Proj(inner, ..) | Place::Index(inner, _) => {
                match cx.store.place(inner) {
                    Some(next) => current = next,
                    None => return false,
                }
            }
        }
    }
    false
}

/// `env`, the environment of a `match` with the fields of the branch taken
/// after it, extended with the proofs of the branch's hypotheses. A value
/// that reduced to the constructor is equal to it, and its indices are the
/// constructor's, so each proof is `.Refl` of its `Eq` (`lang.md` 2.6). A
/// hypothesis whose type is not an `Eq` is a term that cannot be.
pub(crate) fn branch_proofs(
    cx: &Cx,
    env: &Env,
    hypotheses: TelescopeId,
    depth: u32,
) -> Result<Env, CoreError> {
    let binders: Vec<TermId> = cx
        .store
        .telescope(hypotheses)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.ty)
        .collect();
    let mut env = env.clone();
    for ty in binders {
        // Each hypothesis's type stands under the ones before it.
        let ty = eval_at(cx, &env, ty, depth)?;
        let proof = refl_of(cx, &ty, depth)?.ok_or(CoreError::Malformed)?;
        env = env.push(proof);
    }
    Ok(env)
}

// ---- forcing ---------------------------------------------------------------

/// Whether a glued call may be unfolded. Conversion tries its first attempt
/// without unfolding anything.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Unfolding {
    /// Stop at a glued call: see through solved metas and defined variables
    /// only.
    No,
    /// Unfold whatever stands in the way of the head normal form.
    Yes,
}

/// The value in weak head normal form: glued values are unfolded, a solved
/// meta is seen through, and a variable with a local definition is replaced by
/// it.
pub fn force(cx: &Cx, value: Value) -> Result<Value, CoreError> {
    force_at(cx, value, 0)
}

/// The same, counting from a depth a caller already reached. A chain of
/// unfoldings that never ends stops at `MAX_DEPTH`.
pub fn force_at(cx: &Cx, value: Value, depth: u32) -> Result<Value, CoreError> {
    force_at_with(cx, value, depth, Unfolding::Yes)
}

/// The same, saying whether glued calls may be unfolded.
pub fn force_at_with(
    cx: &Cx,
    value: Value,
    depth: u32,
    unfolding: Unfolding,
) -> Result<Value, CoreError> {
    let mut current = value;
    let mut step = depth;
    loop {
        if step >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        step = step.saturating_add(1);
        match current {
            Value::Unfold(head, spine, work) => {
                // A local function that has no arguments yet is a value: there
                // is nothing to compute until it is called.
                let waiting = match &head {
                    UnfoldHead::Fix(id, _) => fix_is_waiting(cx, *id, &spine),
                    UnfoldHead::Global(_) => false,
                };
                if waiting || unfolding == Unfolding::No {
                    return Ok(Value::Unfold(head, spine, work));
                }
                // A value that was unfolded once keeps its answer, so only the
                // first time is work and only that is counted.
                if work.peek(cx).is_none() {
                    cx.count_force();
                }
                current = work.get(cx, step)?;
            }
            Value::Flex(meta, spine) => match solution(cx, meta) {
                Some(value) => current = apply_spine(cx, value, spine, step)?,
                None => return Ok(Value::Flex(meta, spine)),
            },
            Value::Rigid(Head::Var(level), spine) => match cx.def(level).cloned() {
                Some(value) => current = apply_spine(cx, value, spine, step)?,
                None => return Ok(Value::Rigid(Head::Var(level), spine)),
            },
            // A rule of `lang.md` 2.11 fires on closed numbers, and an argument
            // that was an unknown when the call was made is a number once the
            // unknown is solved: `nat(?count)` is stuck, and `nat(1)` is `1`.
            // So the rule is tried again here, where a solved meta is seen
            // through. The globals it is about have no body, so this is no
            // unfolding and `Unfolding::No` does it too. The rest of the spine
            // waited on the call and runs on what the rule gives, as it does
            // for a variable with a definition right above.
            Value::Rigid(Head::Global(id), spine) => match numbers_now(cx, id, &spine, step)? {
                Some((value, rest)) => current = apply_spine(cx, value, rest, step)?,
                None => return Ok(Value::Rigid(Head::Global(id), spine)),
            },
            other => return Ok(other),
        }
    }
}

/// The solution of a meta, when it has one.
fn solution(cx: &Cx, meta: MetaId) -> Option<Value> {
    cx.metas.lookup(meta).cloned()
}

/// One binder of a telescope, opened: its type is a value, under the values
/// the binders before it were given.
#[derive(Clone, Debug)]
pub struct OpenBinder {
    /// How many times the name may be used at runtime, read off `written`
    /// as `Binder::mark_shim` does.
    pub mark: Mark,
    /// The name, for printing only.
    pub name: Name,
    /// The mark written at the head of the type, when one was.
    pub written: Written,
    /// True when a caller leaves this argument out.
    pub implicit: bool,
    /// How a call gives its argument.
    pub role: Role,
    /// True for a `const` binder.
    pub key: bool,
    /// Its default, under the values before it.
    pub default: Option<Value>,
    /// The place whose content this binder is, when it is a twin.
    pub twin_of: Option<Place>,
    /// The same place, read under the values before it.
    pub twin: Option<PlaceValue>,
    /// Its type, under the values before it.
    pub ty: Value,
}

/// Every binder of a closure's telescope, with its type evaluated under the
/// closure's environment extended by the values before it. Conversion and the
/// elaborator walk a `Pi` or a `TupleTy` with this and never build an
/// environment by hand. The values are what the binders stand for: fresh
/// variables when two types are compared, real arguments in a call.
pub fn open_telescope(
    cx: &Cx,
    closure: &Closure,
    values: &[Value],
    depth: u32,
) -> Result<Vec<OpenBinder>, CoreError> {
    let binders = cx
        .store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if binders.len() != values.len() {
        return Err(CoreError::Arity);
    }
    let mut env = closure.env.clone();
    let mut open = Vec::with_capacity(binders.len());
    for (binder, value) in binders.into_iter().zip(values.iter()) {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        let default = match binder.default {
            Some(default) => Some(eval_at(cx, &env, default, depth)?),
            None => None,
        };
        let twin = match binder.twin_of {
            Some(place) => Some(place_value(cx, &env, place, depth)?),
            None => None,
        };
        let held = match twin {
            Some(_) => held_content(cx, &ty, value.clone(), depth)?,
            None => None,
        };
        open.push(OpenBinder {
            mark: binder.mark_shim(),
            name: binder.name,
            written: binder.written,
            implicit: binder.implicit,
            role: binder.role,
            key: binder.key,
            default,
            twin_of: binder.twin_of,
            twin: twin.clone(),
            ty,
        });
        env = match (twin, held) {
            (Some(place), Some(content)) => env.push_twin_holding(value.clone(), content, place),
            (Some(place), None) => env.push_twin(value.clone(), place),
            (None, _) => env.push(value.clone()),
        };
    }
    Ok(open)
}

/// The body of a closure under the values its binders stand for: the result of
/// a `Pi`, the body of a `Lam`. It extends the environment with the values it
/// is given, in order, and counts them itself: a local function is opened with
/// one value more, because its body stands under the function too.
///
/// The closure of a `TupleTy` has no body of its own: its `body` is the tuple
/// type it came from, so this gives that type again. A caller that walks a
/// tuple type wants `open_telescope` alone.
pub fn close_body(
    cx: &Cx,
    closure: &Closure,
    values: &[Value],
    depth: u32,
) -> Result<Value, CoreError> {
    // A local function is opened with one value more than its telescope,
    // itself, which is no twin.
    let binders = (cx.store.telescope_len(closure.telescope) as usize).min(values.len());
    let (params, rest) = values.split_at(binders);
    let env = bind_telescope(cx, &closure.env, closure.telescope, params, depth)?;
    let env = env.extend(rest.iter().cloned());
    eval_at(cx, &env, closure.body, depth)
}

/// A length as a `u32`. A run never makes more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// Runs every elimination of a spine on a value, the first one first.
pub fn apply_spine(cx: &Cx, value: Value, spine: Spine, depth: u32) -> Result<Value, CoreError> {
    let mut current = value;
    for elim in spine {
        current = match elim {
            Elim::App(args) => apply_at(cx, current, args, depth)?,
            Elim::Proj(field, name) => project_at(cx, current, field, name, depth)?,
            Elim::Match(id, env) => match_value(cx, current, id, env, depth)?,
        };
    }
    Ok(current)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Ix;

    #[test]
    fn a_context_hands_its_parts_back() {
        let cx = Cx::default();
        assert_eq!(cx.store().term_count(), 0);
        assert_eq!(cx.signature().global_count(), 0);
        assert_eq!(cx.metas().count(), 0);
        let (store, signature, metas) = cx.into_parts();
        assert_eq!(store.term_count(), 0);
        assert_eq!(signature.global_count(), 0);
        assert_eq!(metas.count(), 0);
    }

    #[test]
    fn a_variable_is_in_the_program_until_its_scope_ends() {
        let mut cx = Cx::default();
        assert!(!cx.in_program(Lvl(0)));
        cx.hold_in_program(Lvl(0));
        cx.hold_in_program(Lvl(2));
        assert!(cx.in_program(Lvl(0)));
        assert!(!cx.in_program(Lvl(1)));
        assert!(cx.in_program(Lvl(2)));
        // A binder that takes the level of one that went out of scope is
        // the only one there, and the ones above it are gone.
        cx.hold_in_program(Lvl(1));
        assert!(cx.in_program(Lvl(1)));
        assert!(!cx.in_program(Lvl(2)));
        cx.leave_program(Lvl(1));
        assert!(cx.in_program(Lvl(0)));
        assert!(!cx.in_program(Lvl(1)));
        cx.leave_program(Lvl(0));
        assert!(!cx.in_program(Lvl(0)));
    }

    #[test]
    fn a_local_definition_lasts_until_it_is_popped() {
        let mut cx = Cx::default();
        assert!(cx.def(Lvl(0)).is_none());
        cx.push_def(Lvl(0), Value::U64(1));
        assert_eq!(cx.def_count(), 1);
        assert!(matches!(cx.def(Lvl(0)), Some(Value::U64(1))));
        assert!(cx.pop_def());
        assert!(cx.def(Lvl(0)).is_none());
        assert!(!cx.pop_def());
    }

    #[test]
    fn the_innermost_definition_of_a_variable_wins() {
        let mut cx = Cx::default();
        cx.push_def(Lvl(2), Value::U64(1));
        cx.push_def(Lvl(2), Value::U64(2));
        assert!(matches!(cx.def(Lvl(2)), Some(Value::U64(2))));
        cx.truncate_defs(1);
        assert!(matches!(cx.def(Lvl(2)), Some(Value::U64(1))));
        cx.truncate_defs(0);
        assert!(cx.def(Lvl(2)).is_none());
    }

    #[test]
    fn a_term_that_is_not_in_the_store_is_an_error_and_not_a_panic() {
        let cx = Cx::default();
        assert_eq!(
            eval(&cx, &Env::empty(), TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
    }

    #[test]
    fn a_variable_that_the_environment_does_not_hold_is_an_error() {
        let mut store = TermStore::new();
        let term = store.add(Term::Var(Ix(0)), crate::ids::Origin::CHECKER);
        let cx = Cx::new(store, Signature::new(), MetaStore::new());
        assert_eq!(eval(&cx, &Env::empty(), term).err(), Some(CoreError::BadId));
    }

    #[test]
    fn nothing_runs_past_the_depth_limit() {
        let cx = Cx::default();
        let env = Env::empty();
        assert_eq!(
            eval_at(&cx, &env, TermId::new(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            apply_at(&cx, Value::U64(1), no_values(), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            project_at(&cx, Value::U64(1), 0, Name(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            force_at(&cx, Value::U64(1), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn the_force_counter_counts_each_glued_value_once() {
        use crate::signature::{GlobalDecl, GlobalKind};

        let mut store = TermStore::new();
        let body = store.add(Term::U64(7), crate::ids::Origin::CHECKER);
        let mut signature = Signature::new();
        let id = signature.add_global(GlobalDecl {
            name: Name(0),
            ty: body,
            body: Some(body),
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let term = store.add(Term::Global(id), crate::ids::Origin::CHECKER);
        let cx = Cx::new(store, signature, MetaStore::new());

        assert_eq!(cx.forces(), 0);
        let value = eval(&cx, &Env::empty(), term).unwrap_or(Value::U64(0));
        // Evaluating a global glues it; nothing is unfolded yet.
        assert_eq!(cx.forces(), 0);
        assert!(matches!(force(&cx, value.clone()), Ok(Value::U64(7))));
        assert_eq!(cx.forces(), 1);
        // The same value keeps its answer, so forcing it again is no work.
        assert!(matches!(force(&cx, value), Ok(Value::U64(7))));
        assert_eq!(cx.forces(), 1);
    }

    #[test]
    fn a_value_that_is_not_a_function_takes_no_argument() {
        let cx = Cx::default();
        assert_eq!(
            apply(&cx, Value::U64(1), Args::from(vec![Value::U64(2)])).err(),
            Some(CoreError::Arity)
        );
        // With no argument it stays what it was.
        assert!(matches!(
            apply(&cx, Value::U64(1), no_values()),
            Ok(Value::U64(1))
        ));
    }

    #[test]
    fn a_call_with_no_argument_runs_the_body() {
        use crate::testing::Builder;
        let mut b = Builder::new();
        let u64_ty = b.sort();
        let seven = b.u64_lit(7);
        let fun_ty = b.pi(&[], u64_ty);
        let fun = b.lam(&[], seven);
        let answer = b.define("answer", fun_ty, fun);
        let head = b.global(answer);
        let call = b.app(head, &[]);
        let loose = b.declare("loose", fun_ty);
        let loose_head = b.global(loose);
        let loose_call = b.app(loose_head, &[]);
        let cx = b.take_cx();
        let env = Env::empty();

        // `answer()` is 7, and `answer` alone is the function.
        let called = eval(&cx, &env, call).and_then(|value| force(&cx, value));
        assert!(matches!(called, Ok(Value::U64(7))));
        let alone = eval(&cx, &env, head).and_then(|value| force(&cx, value));
        assert!(matches!(alone, Ok(Value::Lam(_))));
        // A call of a function with no body is stuck with its `()` kept, so
        // it is never the same value as the function.
        let stuck = eval(&cx, &env, loose_call).and_then(|value| force(&cx, value));
        let Ok(Value::Rigid(Head::Global(id), spine)) = stuck else {
            panic!("a call of an axiom is stuck");
        };
        assert_eq!(id, loose);
        assert!(matches!(spine.as_slice(), [Elim::App(args)] if args.is_empty()));
    }
}
