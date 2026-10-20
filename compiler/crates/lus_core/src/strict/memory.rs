//! The checker's memory (`lang.md` 2.15): the cells a strict evaluation
//! makes, and the functions of a read and a write of `memory.lus`, which
//! have their equations here.
//!
//! **An address is a symbol and a path.** The address of a cell the run
//! made is a variable that no scope binds, one for each cell. Nothing is
//! known of it but what its type says, which is what `lang.md` 2.10 says of
//! the address of a new cell, and it has no number: a term that asks for one
//! is stuck. No term writes it, so a value that holds one is no value form
//! and cannot leave the run. An address inside a cell is made from the
//! address of the cell by the steps of `lang.md` 2.10: the address of a
//! field is the form `p.f.ref` is, and the address of an element is the
//! `at_cell` at a number that `index` gives. That is the equation of `index`
//! here, and its `same` says the address is that one.
//!
//! **A token is a symbol too.** The body that runs was counted where it was
//! checked, so the run does not count again: an access is passed and given
//! back as a name, and the cell is found by its address alone. What makes or
//! moves tokens only, a tracked function, runs nothing.
//!
//! **A cell holds a value.** It is empty, or it holds one value. Once a part
//! of it is read or written through an address inside it, it holds one
//! content for each element of an array, or for each field of a record that
//! was reached, and the fields not reached stay in the value the record had.
//! A field that is erased or a token has no cell (`lang.md` 2.10): what a
//! read of a whole record needs of it, and of the parameters a some-type
//! leaves out, comes from the content of the access, which the checker
//! proved, since none of it runs.

use std::collections::BTreeMap;

use super::{Next, Run, Slot, Stop, Stuck};
use crate::check::tokens::is_some_type;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{self, force};
use crate::ids::{CtorId, GlobalId, Lvl, Name, TermId};
use crate::integer::IntegerType;
use crate::nat::BigUint;
use crate::term::{Binder, Written};
use crate::value::{Args, Closure, Elim, Env, FormValue, Head, Lazy, UnfoldHead, Value};

/// The level of the first symbol. No scope is that deep.
pub(super) const SYMBOL_BASE: u32 = 1 << 30;

/// How many cells and elements the checker's memory may hold. Past it the
/// run is cut short, as it is past its steps.
const CELL_LIMIT: u64 = 1 << 24;

/// What a cell holds.
enum Content {
    /// Nothing: `.Uninit`.
    Empty,
    /// One value.
    Whole(Value),
    /// An array, element by element: the type of the elements, and the
    /// content of each element.
    Cells(Value, Vec<Content>),
    /// A record, field by field.
    Fields(Fields),
}

/// A record whose fields were reached one by one.
struct Fields {
    /// The type of the cell of the record.
    ty: Value,
    /// The value the record had when a field was first reached, if it had
    /// one: a field not reached since is the field of that value.
    shell: Option<Value>,
    /// The content of each field reached, by its number. A field is held
    /// as the constructor holds it, never as the some-type of its cell.
    parts: BTreeMap<u32, Content>,
}

/// The cells of one run.
#[derive(Default)]
pub(super) struct Memory {
    /// How many symbols the run made.
    symbols: u32,
    /// What each cell holds, by the number of its address.
    cells: BTreeMap<u32, Content>,
    /// The type of what each cell holds, `T` of its `Ref(T)`.
    types: BTreeMap<u32, Lazy<Value>>,
    /// How many values the cells hold, counted against the limit.
    held: u64,
}

/// A function of `memory.lus` that has an equation in the checker's memory.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Read,
    MoveOut,
    Write,
    Set,
    ReadAt,
    MoveOutAt,
    WriteAt,
    SetAt,
}

impl Op {
    /// Where the address, the index and the value written stand among the
    /// arguments, and how many arguments there are.
    fn places(self) -> (usize, Option<usize>, Option<usize>, usize) {
        match self {
            Op::Read => (1, None, None, 6),
            Op::MoveOut => (1, None, None, 5),
            Op::Write => (1, None, Some(3), 4),
            Op::Set => (1, None, Some(4), 5),
            Op::ReadAt => (2, Some(5), None, 9),
            Op::MoveOutAt => (2, Some(4), None, 8),
            Op::WriteAt => (2, Some(4), Some(8), 9),
            Op::SetAt => (2, Some(4), Some(7), 8),
        }
    }
}

/// One step of an address inside a cell (`lang.md` 2.10).
enum Step {
    /// The field of a record, by its number.
    Field(u32),
    /// The element at a number of an array: the type of the elements, the
    /// length the address names, and the number.
    Element {
        elem: Value,
        count: Value,
        index: u64,
    },
}

/// Where an address points: a cell, and the steps inside it, outermost
/// first.
struct Place {
    cell: u32,
    steps: Vec<Step>,
}

/// What a call does at the place it names.
#[derive(Clone)]
struct Action {
    kind: Kind,
    /// The type the call reads or writes at, `T` of its `Ref(T)`.
    ty: Value,
    /// What the content of the access says the place holds, when the call
    /// names it: `v` of `.Init(v)`.
    base: Option<Value>,
}

#[derive(Clone)]
enum Kind {
    /// A read, which leaves the place empty when it moves.
    Read { moves: bool },
    /// A write of that value.
    Write(Value),
}

/// What a record in a cell is made of: the parameters a some-type leaves
/// out, if the cell is of one, and the record itself.
struct View {
    /// The some-type, and its binders: the parameters, then `self`.
    outer: Option<(Closure, Vec<Binder>)>,
    inner: Inner,
}

enum Inner {
    /// A type with one constructor: the constructor, the parameters of the
    /// type, and the fields.
    Ctor {
        ctor: CtorId,
        params: Vec<Value>,
        binders: Vec<Binder>,
    },
    /// A tuple type that is no some-type: the type, and its fields.
    Tuple {
        ty: Value,
        closure: Closure,
        binders: Vec<Binder>,
    },
}

impl Inner {
    fn binders(&self) -> &[Binder] {
        match self {
            Inner::Ctor { binders, .. } | Inner::Tuple { binders, .. } => binders,
        }
    }
}

/// True for a value that is a symbol of the checker's memory.
pub(super) fn is_symbol(level: Lvl) -> bool {
    level.0 >= SYMBOL_BASE && level.0 != u32::MAX
}

/// What stands for a binder whose value no one reads: a field before the
/// one whose type is asked, where only the head of that type matters.
fn unread() -> Value {
    Value::var(Lvl(u32::MAX))
}

/// A number as a `u32`. A record never declares more fields than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

impl Run<'_, '_> {
    /// A new symbol.
    fn symbol(&mut self) -> Result<(u32, Value), Stop> {
        let number = self.memory.symbols;
        let level = SYMBOL_BASE.checked_add(number).ok_or(Stop::CutShort)?;
        if level == u32::MAX {
            return Err(Stop::CutShort);
        }
        self.memory.symbols = number.saturating_add(1);
        Ok((number, Value::var(Lvl(level))))
    }

    /// The cell of a local (`lang.md` 2.10): its address, the access to it,
    /// empty, and its frame mark. `ty` is the type of the three, a term read
    /// in `env`, and `held` the type of what the cell holds, a term read in
    /// `held_env`.
    pub(super) fn new_cell(
        &mut self,
        env: Env,
        ty: TermId,
        held_env: Env,
        held: TermId,
    ) -> Result<Value, Stop> {
        self.step()?;
        let (number, at) = self.symbol()?;
        let (_, access) = self.symbol()?;
        let (_, frame) = self.symbol()?;
        self.memory.cells.insert(number, Content::Empty);
        let held = Lazy::new(move |cx, depth| eval::eval_at(cx, &held_env, held, depth));
        self.memory.types.insert(number, held);
        let ty = Lazy::new(move |cx, depth| eval::eval_at(cx, &env, ty, depth));
        Ok(Value::Tuple(ty, Args::from(vec![at, access, frame])))
    }

    /// What a call of `checker_heap` or `close_checker_heap` gives (`lang.md`
    /// 2.15, 4.2): the `Heap` of the checker's memory, a token and so a
    /// symbol, and `Unit` for the second, which takes it back. `None` for any
    /// other global.
    pub(super) fn checker_heap(&mut self, id: GlobalId) -> Result<Option<Value>, Stop> {
        let builtins = *self.cx.signature().builtins();
        if builtins.checker_heap == Some(id) {
            self.step()?;
            let (_, heap) = self.symbol()?;
            return Ok(Some(heap));
        }
        if builtins.close_checker_heap != Some(id) {
            return Ok(None);
        }
        let unit = builtins.unit.ok_or(CoreError::Malformed)?;
        let decl = self.cx.signature().type_con(unit).ok_or(CoreError::BadId)?;
        let ctor = *decl.ctors.first().ok_or(CoreError::Malformed)?;
        self.step()?;
        Ok(Some(Value::Ctor(ctor, Args::from(Vec::new()))))
    }

    /// The function of a read or a write a global is, if it is one.
    pub(super) fn memory_op(&self, id: GlobalId) -> Option<Op> {
        let b = self.cx.signature().builtins();
        let found = [
            (b.read, Op::Read),
            (b.move_out, Op::MoveOut),
            (b.write, Op::Write),
            (b.set, Op::Set),
            (b.read_at, Op::ReadAt),
            (b.move_out_at, Op::MoveOutAt),
            (b.write_at, Op::WriteAt),
            (b.set_at, Op::SetAt),
        ]
        .into_iter()
        .find(|(global, _)| *global == Some(id))?;
        Some(found.1)
    }

    /// True for a value that stands for a token, or for what only the
    /// checker reads of a call: a symbol, a built-in form of memory, or the
    /// call of a function that is not in the program. What runs passes it on
    /// and takes its fields by name, and never computes with it.
    pub(super) fn is_a_name(&mut self, value: &Value) -> Result<bool, Stop> {
        match value {
            Value::Rigid(Head::Var(level), _) => Ok(is_symbol(*level)),
            Value::Rigid(Head::Form(_), _) => Ok(true),
            Value::Rigid(Head::Global(id), spine) if !spine.is_empty() => {
                let ty = self.global_type(*id)?;
                self.erased_global(*id, &ty)
            }
            _ => Ok(false),
        }
    }

    /// The place an address names. An address the run did not make is
    /// stuck at what stopped it: a variable of the scope it stands on, or
    /// else the function `id` that asked, which has no equation on it.
    fn place(&mut self, id: GlobalId, at: &Value) -> Result<Place, Stop> {
        let mut steps = Vec::new();
        let mut at = at.clone();
        let mut forced = false;
        for _ in 0..MAX_DEPTH {
            if let Value::Rigid(Head::Var(level), spine) = &at
                && spine.is_empty()
                && is_symbol(*level)
            {
                let cell = level.0.saturating_sub(SYMBOL_BASE);
                if !self.memory.cells.contains_key(&cell) {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                steps.reverse();
                return Ok(Place { cell, steps });
            }
            if let Some((step, base)) = self.step_of(id, &at)? {
                steps.push(step);
                at = base;
                forced = false;
                continue;
            }
            if forced {
                return Err(Stop::Stuck(self.address_stuck(id, &at)));
            }
            at = self.whnf(at)?;
            forced = true;
        }
        Err(Stop::CutShort)
    }

    /// The last step of an address inside a cell, and the address it is a
    /// step from: the form of the address of a field, or a call of `at_cell`
    /// at a number, read as it is written, before it unfolds.
    fn step_of(&mut self, id: GlobalId, at: &Value) -> Result<Option<(Step, Value)>, Stop> {
        let at_cell = self.cx.signature().builtins().at_cell;
        match at {
            Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &**form {
                FormValue::Field(base, field, _) => Ok(Some((Step::Field(*field), base.clone()))),
                _ => Ok(None),
            },
            Value::Rigid(Head::Global(global), spine)
            | Value::Unfold(UnfoldHead::Global(global), spine, _)
                if Some(*global) == at_cell =>
            {
                let [Elim::App(args)] = spine.as_slice() else {
                    return Ok(None);
                };
                let [elem, count, base, index] = &args[..] else {
                    return Ok(None);
                };
                let Some(index) = eval::number_of(self.cx, index.clone(), 0)? else {
                    return Err(Stop::Stuck(Stuck::Extern(id)));
                };
                let index = u64::try_from(index).map_err(|_| Stop::Stuck(Stuck::Owes(id)))?;
                let step = Step::Element {
                    elem: elem.clone(),
                    count: count.clone(),
                    index,
                };
                Ok(Some((step, base.clone())))
            }
            _ => Ok(None),
        }
    }

    /// What stopped an address that is no address of the checker's memory
    /// (`lang.md` 2.15, LUS2029): a variable of the scope the run stands
    /// in, or else the function that asked. A symbol is never named: it is
    /// no variable of the program.
    fn address_stuck(&self, id: GlobalId, at: &Value) -> Stuck {
        match at {
            Value::Rigid(Head::Var(level), _)
                if !is_symbol(*level) && (level.0 as usize) < self.scope.types.len() =>
            {
                Stuck::Var(*level)
            }
            _ => Stuck::Extern(id),
        }
    }

    /// An index the program gives, a `u64` literal. A variable of the scope
    /// stops the run there; anything else stops it at the function.
    fn literal_index(&mut self, id: GlobalId, index: Value) -> Result<u64, Stop> {
        match self.whnf(index)? {
            Value::Integer(IntegerType::U64, index) => Ok(index),
            other => Err(Stop::Stuck(self.address_stuck(id, &other))),
        }
    }

    /// A call of `index` (`lang.md` 2.10) on an address of the checker's
    /// memory: the address of the element at `i`, `at_cell(at, nat(i))`,
    /// which is what its `same` says. An `i` that is not below the length
    /// does not meet what `index` owes. `None` for an address the run did
    /// not make, which stays stuck at `index`.
    pub(super) fn run_index(&mut self, id: GlobalId, args: &[Slot]) -> Result<Option<Next>, Stop> {
        if args.len() != 5 {
            return Err(Stop::Core(CoreError::Arity));
        }
        let values = self.values(args)?;
        let (Some(elem), Some(count), Some(at), Some(index)) =
            (values.first(), values.get(1), values.get(2), values.get(3))
        else {
            return Err(Stop::Core(CoreError::Arity));
        };
        match self.place(id, at) {
            Ok(_) => {}
            Err(Stop::Stuck(_)) => return Ok(None),
            Err(other) => return Err(other),
        }
        let index = self.literal_index(id, index.clone())?;
        if let Some(length) = eval::number_of(self.cx, count.clone(), 0)?
            && BigUint::from(index) >= length
        {
            return Err(Stop::Stuck(Stuck::Owes(id)));
        }
        self.step()?;
        let at_cell = self
            .cx
            .signature()
            .builtins()
            .at_cell
            .ok_or(CoreError::Malformed)?;
        let args = vec![
            elem.clone(),
            count.clone(),
            at.clone(),
            Value::Nat(BigUint::from(index)),
        ];
        let cell = eval::apply(
            self.cx,
            Value::Rigid(Head::Global(at_cell), Vec::new()),
            Args::from(args),
        )?;
        let same = self.symbol()?.1;
        Ok(Some(Next::Done(self.result(
            id,
            &values,
            vec![cell, same],
        )?)))
    }

    /// A call of a function of a read or a write: what it does at the place
    /// it names, a step, and the tuple it gives.
    pub(super) fn run_memory(
        &mut self,
        op: Op,
        id: GlobalId,
        args: Vec<Slot>,
    ) -> Result<Next, Stop> {
        let (at, index, written, count) = op.places();
        if args.len() != count {
            return Err(Stop::Core(CoreError::Arity));
        }
        let ready = |place: usize| match args.get(place) {
            Some(Slot::Ready(value)) => Ok(value.clone()),
            _ => Err(Stop::Core(CoreError::Malformed)),
        };
        let mut place = self.place(id, &ready(at)?)?;
        let values = self.values(&args)?;
        if let Some(index) = index {
            // A function at an index reads its array at `T` and `n`: its
            // first two arguments.
            let index = self.literal_index(id, ready(index)?)?;
            let (Some(elem), Some(count)) = (values.first(), values.get(1)) else {
                return Err(Stop::Core(CoreError::Arity));
            };
            place.steps.push(Step::Element {
                elem: elem.clone(),
                count: count.clone(),
                index,
            });
        }
        let kind = match written {
            None => Kind::Read {
                moves: matches!(op, Op::MoveOut | Op::MoveOutAt),
            },
            Some(place) => Kind::Write(ready(place)?),
        };
        // `read` and `move_out` name the content of the cell third.
        let base = match op {
            Op::Read | Op::MoveOut => values.get(2).and_then(|content| self.init_of(content)),
            _ => None,
        };
        let ty = values.first().cloned().ok_or(CoreError::Arity)?;
        self.step()?;
        let got = self.at_place(id, place, Action { kind, ty, base })?;
        let mut fields = Vec::new();
        if let Some(got) = got {
            fields.push(got);
            fields.push(self.symbol()?.1);
        }
        fields.push(self.symbol()?.1);
        Ok(Next::Done(self.result(id, &values, fields)?))
    }

    /// The tuple a function of memory gives: its fields, at the type of its
    /// result read under every argument. Its erased fields and its tokens
    /// are names.
    fn result(
        &mut self,
        id: GlobalId,
        values: &[Value],
        fields: Vec<Value>,
    ) -> Result<Value, Stop> {
        let Value::Pi(closure, _) = self.global_type(id)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let env = closure.env.extend(values.iter().cloned());
        let body = closure.body;
        let ty = Lazy::new(move |cx, depth| eval::eval_at(cx, &env, body, depth));
        Ok(Value::Tuple(ty, Args::from(fields)))
    }

    /// `v` of a content `.Init(v)`, as far as the lazy evaluator sees it.
    fn init_of(&self, content: &Value) -> Option<Value> {
        let init = self.cx.signature().builtins().init?;
        match force(self.cx, content.clone()).ok()? {
            Value::Ctor(id, args) if id == init => args.last().cloned(),
            _ => None,
        }
    }

    /// Does `action` at a place. The cell is taken out while the path is
    /// walked, so nothing reached on the way can name it.
    fn at_place(
        &mut self,
        id: GlobalId,
        place: Place,
        action: Action,
    ) -> Result<Option<Value>, Stop> {
        let ty = self
            .memory
            .types
            .get(&place.cell)
            .cloned()
            .ok_or(CoreError::Malformed)?
            .get(self.cx, 0)?;
        let mut content = self
            .memory
            .cells
            .remove(&place.cell)
            .ok_or(CoreError::Malformed)?;
        let done = self.at_path(id, &mut content, ty, &place.steps, action);
        self.memory.cells.insert(place.cell, content);
        done
    }

    /// Does `action` at the end of `steps` from a content of type `ty`.
    fn at_path(
        &mut self,
        id: GlobalId,
        content: &mut Content,
        ty: Value,
        steps: &[Step],
        action: Action,
    ) -> Result<Option<Value>, Stop> {
        let Some((step, rest)) = steps.split_first() else {
            return self.at_end(id, content, action);
        };
        match step {
            Step::Element { elem, count, index } => {
                self.as_cells(id, content, elem, count)?;
                let Content::Cells(_, items) = content else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                // An element past the end is no cell of the array: the
                // call does not meet the `inside` it owes.
                let item = usize::try_from(*index)
                    .ok()
                    .and_then(|index| items.get_mut(index))
                    .ok_or(Stop::Stuck(Stuck::Owes(id)))?;
                self.at_path(id, item, elem.clone(), rest, action)
            }
            Step::Field(field) => {
                let view = self.view(&ty, None)?;
                self.as_fields(content, &ty)?;
                let Content::Fields(fields) = content else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                if !fields.parts.contains_key(field) {
                    let part = match &fields.shell {
                        Some(shell) => Content::Whole(self.field_of(shell, &view, *field)?),
                        None => Content::Empty,
                    };
                    self.hold(1)?;
                    fields.parts.insert(*field, part);
                }
                let declared = self.field_type(&view, *field, &[])?;
                let part = fields.parts.get_mut(field).ok_or(CoreError::Malformed)?;
                if !rest.is_empty() || !self.packed(&action.ty, &declared)? {
                    return self.at_path(id, part, declared, rest, action);
                }
                // The cell of a field whose type names other fields holds
                // the some-type of what it names and of the field (`lang.md`
                // 2.10): the call reads and writes that, and the record
                // holds the field.
                let self_place = self.self_place(&action.ty)?;
                match action.kind {
                    Kind::Write(value) => {
                        let value = self.whnf(value)?;
                        let value = eval::project(self.cx, value, self_place.0, self_place.1)?;
                        let action = Action {
                            kind: Kind::Write(value),
                            ..action
                        };
                        self.at_path(id, part, declared, rest, action)
                    }
                    Kind::Read { .. } => {
                        let outer = action.base.clone();
                        let base = outer.as_ref().and_then(|outer| {
                            eval::project(self.cx, outer.clone(), self_place.0, self_place.1).ok()
                        });
                        let ty = action.ty.clone();
                        let action = Action { base, ..action };
                        match self.at_path(id, part, declared, rest, action)? {
                            Some(got) => Ok(Some(self.pack(&ty, got, outer.as_ref())?)),
                            None => Ok(None),
                        }
                    }
                }
            }
        }
    }

    /// Does `action` on the content at the end of a path.
    fn at_end(
        &mut self,
        id: GlobalId,
        content: &mut Content,
        action: Action,
    ) -> Result<Option<Value>, Stop> {
        match action.kind {
            Kind::Read { moves } => {
                let got = self.whole(id, content, action.base.as_ref())?;
                if moves {
                    *content = Content::Empty;
                }
                Ok(Some(got))
            }
            Kind::Write(value) => {
                self.hold(1)?;
                *content = Content::Whole(value);
                Ok(None)
            }
        }
    }

    /// The value a content holds, for a read of the whole. A content that
    /// is not full does not meet the `full` a read owes (`lang.md` 2.10).
    fn whole(
        &mut self,
        id: GlobalId,
        content: &Content,
        base: Option<&Value>,
    ) -> Result<Value, Stop> {
        match content {
            Content::Empty => Err(Stop::Stuck(Stuck::Owes(id))),
            Content::Whole(value) => Ok(value.clone()),
            Content::Cells(elem, items) => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(self.whole(id, item, None)?);
                }
                self.list_of(elem.clone(), values)
            }
            Content::Fields(fields) => self.record(id, fields, base),
        }
    }

    /// The value of a record reached field by field: the value it had with
    /// the fields reached since put in, or, when it had none, the
    /// constructor applied to its fields. A field that is erased or a token
    /// has no cell, and comes from `base`, what the content of the access
    /// says the record is.
    fn record(
        &mut self,
        id: GlobalId,
        fields: &Fields,
        base: Option<&Value>,
    ) -> Result<Value, Stop> {
        let view = self.view(&fields.ty, None)?;
        let some = view.outer.as_ref().map(|(_, binders)| binders.clone());
        if let Some(shell) = &fields.shell {
            let shell = self.whnf(shell.clone())?;
            let binders = view.inner.binders();
            let Some(outer) = some else {
                return self.put_in(id, shell, &fields.parts, binders, base);
            };
            let Value::Tuple(ty, items) = shell else {
                return Err(Stop::Core(CoreError::Malformed));
            };
            let place = outer.len().saturating_sub(1);
            let name = outer.last().ok_or(CoreError::Malformed)?.name;
            let inner = items.get(place).cloned().ok_or(CoreError::Malformed)?;
            let inner = self.whnf(inner)?;
            let base = base.and_then(|base| self.lazy_field(base, place, name));
            let inner = self.put_in(id, inner, &fields.parts, binders, base.as_ref())?;
            let mut items = items.to_vec();
            *items.get_mut(place).ok_or(CoreError::Malformed)? = inner;
            return Ok(Value::Tuple(ty, Args::from(items)));
        }
        // The parameters a some-type leaves out are erased: they are what
        // the content says, and the record is read under them.
        let (view, outer) = match some {
            Some(binders) => {
                let mut left = Vec::with_capacity(binders.len());
                let before = binders.len().saturating_sub(1);
                for (place, binder) in binders.iter().take(before).enumerate() {
                    left.push(self.erased_part(base, place, binder.name)?);
                }
                let view = self.view(&fields.ty, Some(&left))?;
                let name = binders.last().ok_or(CoreError::Malformed)?.name;
                (view, Some((left, name)))
            }
            None => (view, None),
        };
        let inner_base = match &outer {
            Some((left, name)) => base.and_then(|base| self.lazy_field(base, left.len(), *name)),
            None => base.cloned(),
        };
        let binders = view.inner.binders().to_vec();
        let mut built = Vec::with_capacity(binders.len());
        for (field, binder) in binders.iter().enumerate() {
            let part_base = inner_base
                .as_ref()
                .and_then(|base| self.lazy_field(base, field, binder.name));
            let value = match fields.parts.get(&count(field)) {
                Some(part) => self.whole(id, part, part_base.as_ref())?,
                None => {
                    let declared = self.field_type(&view, count(field), &built)?;
                    let runs = !matches!(binder.written, Written::Ghost | Written::Tracked)
                        && !self.erased_value(&declared)?;
                    if runs {
                        return Err(Stop::Stuck(Stuck::Owes(id)));
                    }
                    match part_base {
                        Some(value) => value,
                        None => self.symbol()?.1,
                    }
                }
            };
            built.push(value);
        }
        let inner = match view.inner {
            Inner::Ctor { ctor, params, .. } => {
                let mut args = params;
                args.extend(built);
                Value::Ctor(ctor, Args::from(args))
            }
            Inner::Tuple { ty, .. } => Value::Tuple(Lazy::ready(ty), Args::from(built)),
        };
        Ok(match outer {
            Some((mut left, _)) => {
                left.push(inner);
                Value::Tuple(Lazy::ready(fields.ty.clone()), Args::from(left))
            }
            None => inner,
        })
    }

    /// A record value, a constructor or a tuple, with the fields reached
    /// put in.
    fn put_in(
        &mut self,
        id: GlobalId,
        value: Value,
        parts: &BTreeMap<u32, Content>,
        binders: &[Binder],
        base: Option<&Value>,
    ) -> Result<Value, Stop> {
        let (before, mut items) = match &value {
            Value::Ctor(ctor, args) => (self.ctor_arity(*ctor)?.0, args.to_vec()),
            Value::Tuple(_, items) => (0, items.to_vec()),
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
        for (field, part) in parts {
            let place = before.saturating_add(*field as usize);
            let name = binders
                .get(*field as usize)
                .ok_or(CoreError::Malformed)?
                .name;
            let part_base = base.and_then(|base| self.lazy_field(base, *field as usize, name));
            let got = self.whole(id, part, part_base.as_ref())?;
            *items.get_mut(place).ok_or(CoreError::Malformed)? = got;
        }
        Ok(match value {
            Value::Ctor(ctor, _) => Value::Ctor(ctor, Args::from(items)),
            Value::Tuple(ty, _) => Value::Tuple(ty, Args::from(items)),
            _ => return Err(Stop::Core(CoreError::Malformed)),
        })
    }

    /// A field of a value as the lazy evaluator projects it: an erased part
    /// that nothing runs.
    fn lazy_field(&self, value: &Value, field: usize, name: Name) -> Option<Value> {
        eval::project(self.cx, value.clone(), count(field), name).ok()
    }

    /// An erased part of a record: the field of `base` when there is one,
    /// and a name when there is none, which nothing runs.
    fn erased_part(
        &mut self,
        base: Option<&Value>,
        field: usize,
        name: Name,
    ) -> Result<Value, Stop> {
        match base.and_then(|base| self.lazy_field(base, field, name)) {
            Some(value) => Ok(value),
            None => Ok(self.symbol()?.1),
        }
    }

    /// The field a record value holds, as its constructor holds it.
    fn field_of(&mut self, shell: &Value, view: &View, field: u32) -> Result<Value, Stop> {
        let mut value = self.whnf(shell.clone())?;
        if let Some((_, binders)) = &view.outer {
            let name = binders.last().ok_or(CoreError::Malformed)?.name;
            let place = count(binders.len().saturating_sub(1));
            value = self.whnf(eval::project(self.cx, value, place, name)?)?;
        }
        let name = view
            .inner
            .binders()
            .get(field as usize)
            .ok_or(CoreError::Malformed)?
            .name;
        match value {
            Value::Ctor(..) | Value::Tuple(..) => Ok(eval::project(self.cx, value, field, name)?),
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// What a record in a cell of type `ty` is made of. `left` is what the
    /// parameters a some-type leaves out stand for, when it is known.
    fn view(&mut self, ty: &Value, left: Option<&[Value]>) -> Result<View, Stop> {
        let telescope = |run: &Self, id| {
            run.cx
                .store()
                .telescope(id)
                .map(<[Binder]>::to_vec)
                .ok_or(Stop::Core(CoreError::BadId))
        };
        let mut outer = None;
        let mut current = ty.clone();
        loop {
            match force(self.cx, current)? {
                Value::TupleTy(closure, class) => {
                    let binders = telescope(self, closure.telescope)?;
                    if outer.is_none() && is_some_type(self.cx, &binders) {
                        // The cell is the cell of the value: its fields are
                        // those of the type of the value (`lang.md` 2.3).
                        let (last, before) = binders.split_last().ok_or(CoreError::Malformed)?;
                        let env = match left {
                            Some(left) => closure.env.extend(left.iter().cloned()),
                            None => closure.env.extend(before.iter().map(|_| unread())),
                        };
                        current = eval::eval_at(self.cx, &env, last.ty, 0)?;
                        outer = Some((closure, binders));
                        continue;
                    }
                    let ty = Value::TupleTy(closure.clone(), class);
                    let inner = Inner::Tuple {
                        ty,
                        closure,
                        binders,
                    };
                    return Ok(View { outer, inner });
                }
                Value::TypeCon(id, args) => {
                    let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                    let [ctor] = decl.ctors.as_slice() else {
                        return Err(Stop::Core(CoreError::Malformed));
                    };
                    let ctor = *ctor;
                    let params = self.cx.store().telescope_len(decl.params) as usize;
                    let fields = self
                        .cx
                        .signature()
                        .ctor(ctor)
                        .ok_or(CoreError::BadId)?
                        .fields;
                    let params = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
                    let binders = telescope(self, fields)?;
                    let inner = Inner::Ctor {
                        ctor,
                        params,
                        binders,
                    };
                    return Ok(View { outer, inner });
                }
                _ => return Err(Stop::Core(CoreError::Malformed)),
            }
        }
    }

    /// The type a record declares for a field, read under the fields before
    /// it: `before` as far as it goes, and a value no one reads past it.
    fn field_type(&mut self, view: &View, field: u32, before: &[Value]) -> Result<Value, Stop> {
        let binders = view.inner.binders();
        let field = field as usize;
        let binder = binders.get(field).ok_or(CoreError::Malformed)?;
        let earlier = (0..field).map(|at| before.get(at).cloned().unwrap_or_else(unread));
        let env = match &view.inner {
            Inner::Ctor { params, .. } => {
                Env::empty().extend(params.iter().cloned()).extend(earlier)
            }
            Inner::Tuple { closure, .. } => closure.env.extend(earlier),
        };
        Ok(eval::eval_at(self.cx, &env, binder.ty, 0)?)
    }

    /// True when a call at the type `ty` reaches a field of the declared
    /// type `declared` through the some-type of its cell (`lang.md` 2.10):
    /// `ty` is a some-type, and not the type of the field itself.
    fn packed(&mut self, ty: &Value, declared: &Value) -> Result<bool, Stop> {
        let Value::TupleTy(closure, _) = force(self.cx, ty.clone())? else {
            return Ok(false);
        };
        let store = self.cx.store();
        let binders = store.telescope(closure.telescope).ok_or(CoreError::BadId)?;
        if !is_some_type(self.cx, binders) {
            return Ok(false);
        }
        match force(self.cx, declared.clone())? {
            Value::TupleTy(own, _) => {
                let names = |id| {
                    store
                        .telescope(id)
                        .map(|binders| binders.iter().map(|binder| binder.name).collect::<Vec<_>>())
                };
                Ok(names(closure.telescope) != names(own.telescope))
            }
            _ => Ok(true),
        }
    }

    /// Where the value stands in a some-type: its number and its name.
    fn self_place(&mut self, ty: &Value) -> Result<(u32, Name), Stop> {
        let Value::TupleTy(closure, _) = force(self.cx, ty.clone())? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?;
        let last = binders.last().ok_or(CoreError::Malformed)?;
        Ok((count(binders.len().saturating_sub(1)), last.name))
    }

    /// The value of a some-type `ty` whose value is `got`. What it leaves
    /// out is erased: it is what the content `base` says.
    fn pack(&mut self, ty: &Value, got: Value, base: Option<&Value>) -> Result<Value, Stop> {
        let Value::TupleTy(closure, _) = force(self.cx, ty.clone())? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .map(<[Binder]>::to_vec)
            .ok_or(CoreError::BadId)?;
        let mut items = Vec::with_capacity(binders.len());
        for (place, binder) in binders
            .iter()
            .take(binders.len().saturating_sub(1))
            .enumerate()
        {
            items.push(self.erased_part(base, place, binder.name)?);
        }
        items.push(got);
        Ok(Value::Tuple(Lazy::ready(ty.clone()), Args::from(items)))
    }

    /// Counts `more` values held against the limit of the memory.
    fn hold(&mut self, more: usize) -> Result<(), Stop> {
        let more = u64::try_from(more).map_err(|_| Stop::CutShort)?;
        self.memory.held = self.memory.held.saturating_add(more);
        if self.memory.held > CELL_LIMIT {
            return Err(Stop::CutShort);
        }
        Ok(())
    }

    /// The list of `items`, whose elements are of the type `elem`: what an
    /// array is as a value (`lang.md` 2.10).
    pub(super) fn list_of(&mut self, elem: Value, items: Vec<Value>) -> Result<Value, Stop> {
        let builtins = *self.cx.signature().builtins();
        let (Some(nil), Some(cons)) = (builtins.nil, builtins.cons) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let mut list = Value::Ctor(nil, Args::from(vec![elem.clone()]));
        for item in items.into_iter().rev() {
            list = Value::Ctor(cons, Args::from(vec![elem.clone(), item, list]));
        }
        Ok(list)
    }

    /// The list of `count` times `item`. It is as long as the source says,
    /// so it is counted against the limit of the memory.
    pub(super) fn repeated(
        &mut self,
        elem: Value,
        item: Value,
        count: usize,
    ) -> Result<Value, Stop> {
        self.hold(count)?;
        self.list_of(elem, vec![item; count])
    }

    /// Makes a content one content for each element. An array cell that is
    /// `.Uninit` is `[.Uninit; n]` to a function at an index (`lang.md`
    /// 2.10), with `n` the length the address names: a length that is no
    /// number is stuck at the function. The list a whole write left is
    /// taken apart once.
    fn as_cells(
        &mut self,
        id: GlobalId,
        content: &mut Content,
        elem: &Value,
        length: &Value,
    ) -> Result<(), Stop> {
        match content {
            Content::Cells(..) => Ok(()),
            Content::Fields(_) => Err(Stop::Core(CoreError::Malformed)),
            Content::Empty => {
                let Some(length) = eval::number_of(self.cx, length.clone(), 0)? else {
                    return Err(Stop::Stuck(Stuck::Extern(id)));
                };
                let length = usize::try_from(length).map_err(|_| Stop::CutShort)?;
                self.hold(length)?;
                let items = std::iter::repeat_with(|| Content::Empty)
                    .take(length)
                    .collect();
                *content = Content::Cells(elem.clone(), items);
                Ok(())
            }
            Content::Whole(list) => {
                let mut rest = list.clone();
                let builtins = *self.cx.signature().builtins();
                let mut items = Vec::new();
                let elem = loop {
                    match self.whnf(rest)? {
                        Value::Ctor(id, args) if Some(id) == builtins.cons && args.len() == 3 => {
                            items.push(Content::Whole(
                                args.get(1).cloned().ok_or(CoreError::Malformed)?,
                            ));
                            rest = args.get(2).cloned().ok_or(CoreError::Malformed)?;
                        }
                        Value::Ctor(id, args) if Some(id) == builtins.nil && args.len() == 1 => {
                            break args.first().cloned().ok_or(CoreError::Malformed)?;
                        }
                        other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
                    }
                };
                self.hold(items.len())?;
                *content = Content::Cells(elem, items);
                Ok(())
            }
        }
    }

    /// Makes a content of type `ty` one content for each field reached.
    fn as_fields(&mut self, content: &mut Content, ty: &Value) -> Result<(), Stop> {
        let shell = match std::mem::replace(content, Content::Empty) {
            Content::Fields(fields) => {
                *content = Content::Fields(fields);
                return Ok(());
            }
            Content::Cells(elem, items) => {
                *content = Content::Cells(elem, items);
                return Err(Stop::Core(CoreError::Malformed));
            }
            Content::Empty => None,
            Content::Whole(value) => Some(value),
        };
        *content = Content::Fields(Fields {
            ty: ty.clone(),
            shell,
            parts: BTreeMap::new(),
        });
        Ok(())
    }
}
