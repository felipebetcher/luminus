//! A record in memory is its fields in memory (`lang.md` 2.10).
//!
//! This is the one fact about memory the checker knows, and `Ptr` and
//! `CellPerm` are the two names it knows it for. It is trusted code
//! (`lang.md` section 0), so it stays small: what a field of a pointer and a
//! field of a permission are, and what the permissions over the fields make
//! together.
//!
//! A field *has a cell* when its mark is not erased and its type has a size
//! (`lang.md` 3.3). A field *has a path* when it has a cell and its type
//! mentions no earlier field of the same constructor: an address alone does
//! not say what the earlier fields hold, so the type of such a field cannot be
//! written from the pointer.
//!
//! The layout this rests on is the one of `lang.md` section 5: the runtime
//! fields in the order they are declared.

use crate::conv::{Conv, ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, project_at};
use crate::ids::{CtorId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use crate::level::LevelGraph;
use crate::term::{Binder, Term};
use crate::value::{Args, Elim, Env, Head, Lazy, Value};

use super::nosize::no_size_at;

/// One of the two types the checker knows a record in memory by.
#[derive(Clone, Debug)]
pub enum Memory {
    /// `Ptr(T)`: the address of a `T`.
    Pointer(Value),
    /// `CellPerm(T, ptr, state, part)`: a permission over the cell at `ptr`.
    Permission(Box<Cell>),
}

/// What a permission speaks of (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub struct Cell {
    /// The type of the record the cell holds.
    pub record: Value,
    /// The address of the cell.
    pub ptr: Value,
    /// What the cell holds: `uninit`, or `init` of a value.
    pub state: Value,
    /// How much of the permission this is.
    pub part: Value,
}

/// Why a field of a record in a cell has no path (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub enum NoPath {
    /// Its mark is erased, so it is no part of the record at runtime.
    Erased,
    /// Its type has no size, so it occupies no cell.
    NoSize,
    /// Its type mentions an earlier field, whose number and name these are.
    Dependent(u32, Name),
}

/// One field of the record a cell holds.
#[derive(Clone, Debug)]
pub struct MemoryField {
    /// Its place among the fields of the record, from zero.
    pub number: u32,
    /// Its name.
    pub name: Name,
    /// Whether it occupies a cell of its own.
    pub cell: bool,
    /// Its type, or why the field has no path.
    pub ty: Result<Value, NoPath>,
}

impl MemoryField {
    /// The type of the field when it has a path, and `None` when it has none.
    pub fn path(&self) -> Option<&Value> {
        match (&self.ty, self.cell) {
            (Ok(ty), true) => Some(ty),
            _ => None,
        }
    }

    /// Why the field has no path, and `None` when it has one.
    pub fn why(&self) -> Option<NoPath> {
        match (&self.ty, self.cell) {
            (Ok(_), true) => None,
            (Err(why), _) => Some(why.clone()),
            // A field that occupies no cell and whose type mentions no earlier
            // field is one the size judgment refused.
            (Ok(_), false) => Some(NoPath::NoSize),
        }
    }
}

/// What the permissions over the fields of a record make together.
#[derive(Clone, Debug)]
pub enum Whole {
    /// The type of the permission over the whole record.
    Type(Value),
    /// The fields are neither all initialised nor all empty: each one with
    /// its name and the state it is in.
    Mixed(Vec<(Name, Value)>),
    /// The record no longer holds together: a field whose type asks for
    /// something else once the other fields have changed.
    DoesNotFit(Box<DoesNotFit>),
}

/// The cell a permission was opened over: what it holds and where it is. The
/// part is not one of them: it is the part every permission over a field
/// agrees on, and the first of them fixes it.
#[derive(Clone, Debug)]
pub struct Opened {
    /// The type of the record the cell holds.
    pub record: Value,
    /// The address of the cell.
    pub ptr: Value,
    /// The state the permission was in when its fields were taken apart.
    pub state: Value,
}

/// A field whose type the new stored value no longer fits (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub struct DoesNotFit {
    /// Its place among the fields of the record.
    pub number: u32,
    /// Its name.
    pub name: Name,
    /// The type the field has.
    pub found: Value,
    /// The type the record asks of it now.
    pub wanted: Value,
}

/// Which of the two memory types a forced type is, or `None` for any other
/// type (`lang.md` 2.10).
pub fn memory_of(cx: &Cx, forced: &Value) -> Option<Memory> {
    let Value::Rigid(Head::Global(id), spine) = forced else {
        return None;
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return None;
    };
    let builtins = cx.signature().builtins();
    if builtins.ptr == Some(*id) && args.len() == 1 {
        return Some(Memory::Pointer(args.first()?.clone()));
    }
    if builtins.cell_perm == Some(*id) && args.len() == 4 {
        return Some(Memory::Permission(Box::new(Cell {
            record: args.first()?.clone(),
            ptr: args.get(1)?.clone(),
            state: args.get(2)?.clone(),
            part: args.get(3)?.clone(),
        })));
    }
    None
}

/// The type `Ptr(T)`, which the field of a pointer stands at.
fn pointer_type(cx: &Cx, record: &Value) -> Result<Value, CoreError> {
    let id = cx.signature().builtins().ptr.ok_or(CoreError::BadId)?;
    let args = Args::from(vec![record.clone()]);
    Ok(Value::Rigid(Head::Global(id), vec![Elim::App(args)]))
}

/// The type `CellPerm(T, ptr, state, part)`.
fn permission_type(cx: &Cx, cell: &Cell) -> Result<Value, CoreError> {
    let id = cx
        .signature()
        .builtins()
        .cell_perm
        .ok_or(CoreError::BadId)?;
    let args = Args::from(vec![
        cell.record.clone(),
        cell.ptr.clone(),
        cell.state.clone(),
        cell.part.clone(),
    ]);
    Ok(Value::Rigid(Head::Global(id), vec![Elim::App(args)]))
}

// ---- the fields of the record a cell holds ----------------------------------

/// Every field of the record a cell holds, with whether it occupies a cell and
/// what its type is (`lang.md` 2.10). `None` when the type is no record type
/// and no tuple type, and then it has no fields in memory at all.
///
/// The size judgment of `lang.md` 3.3 is asked with nothing assumed, of the
/// type as the record declares it: the fields before it stand for variables,
/// so `Eq(Nat, nat(len), n)` has no size whatever `len` holds.
pub fn fields_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    record: &Value,
    rec: u32,
) -> Result<Option<Vec<MemoryField>>, CoreError> {
    let Some(found) = written_fields(cx, record, depth, rec)? else {
        return Ok(None);
    };
    // The variables the earlier fields stand for are in scope while the size
    // of a later one is judged.
    let under = Lvl(depth.0.saturating_add(count(found.len())));
    let mut fields = Vec::with_capacity(found.len());
    for field in found {
        let cell = match field.mark {
            Mark::Erased => false,
            _ => !no_size_at(cx, levels, under, &field.declared, &[], &[], rec)?.is_yes(),
        };
        let ty = match field.mark {
            Mark::Erased => Err(NoPath::Erased),
            _ => field.ty,
        };
        fields.push(MemoryField {
            number: field.number,
            name: field.name,
            cell,
            ty,
        });
    }
    Ok(Some(fields))
}

/// What one field of a memory type stands at: an address is plain data and a
/// permission is linear (`lang.md` 2.10).
pub fn mark_of(memory: &Memory) -> Mark {
    match memory {
        Memory::Pointer(_) => Mark::Many,
        Memory::Permission(_) => Mark::One,
    }
}

/// The record a memory type speaks of.
pub fn record_of(memory: &Memory) -> &Value {
    match memory {
        Memory::Pointer(record) => record,
        Memory::Permission(cell) => &cell.record,
    }
}

/// The mark and the type of `base.number`, where the type of `base` is one of
/// the two memory types (`lang.md` 2.10).
///
/// It does not ask whether the field occupies a cell: that judgment needs the
/// context to change, and it is asked where such a term is built and where it
/// is typed. Here the term is read as it stands, so that a pass that only
/// wants the mark of a path does not walk the size judgment again.
pub fn field_at(
    cx: &Cx,
    memory: &Memory,
    number: u32,
    rec: u32,
) -> Result<(Mark, Value), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match memory {
        Memory::Pointer(record) => {
            let field = one_field(cx, record, number, next)?;
            let ty = field.ty.map_err(|_| CoreError::Malformed)?;
            // The address of a field is plain data, as the address of the
            // record is: the mark of the path is the mark of its base.
            Ok((mark_of(memory), pointer_type(cx, &ty)?))
        }
        Memory::Permission(cell) => {
            let field = one_field(cx, &cell.record, number, next)?;
            let ty = field.ty.map_err(|_| CoreError::Malformed)?;
            let state = field_state(cx, cell, number, field.name, next)?;
            let ptr = project_at(cx, cell.ptr.clone(), number, field.name, next)?;
            let made = permission_type(
                cx,
                &Cell {
                    record: ty,
                    ptr,
                    state,
                    part: cell.part.clone(),
                },
            )?;
            // A permission is linear: one field of it is used once, as the
            // whole of it is (`lang.md` 2.10).
            Ok((mark_of(memory), made))
        }
    }
}

/// The state of one field of a cell: the state of the cell taken apart
/// (`lang.md` 2.10). A state that is neither `uninit` nor `init` of a value
/// the program took apart is a term that cannot be, and the elaborator
/// reports LUS2007 before it builds one.
fn field_state(
    cx: &Cx,
    cell: &Cell,
    number: u32,
    name: Name,
    rec: u32,
) -> Result<Value, CoreError> {
    let Some(state) = state_of(cx, &cell.state, rec)? else {
        return Err(CoreError::Malformed);
    };
    let record = one_field(cx, &cell.record, number, rec)?
        .ty
        .map_err(|_| CoreError::Malformed)?;
    match state {
        State::Uninit(ctor) => Ok(at_type(ctor, &record, None)),
        State::Init(ctor, stored) => {
            let value = stored_field(cx, &stored, number, name, rec)?;
            Ok(at_type(ctor, &record, Some(value)))
        }
    }
}

/// One field of the value a cell holds. The value has to be taken apart
/// already: a variable says nothing about its fields, and `lang.md` 2.10 asks
/// the program to bind `node(item, next) = stored;` first.
fn stored_field(
    cx: &Cx,
    stored: &Value,
    number: u32,
    name: Name,
    rec: u32,
) -> Result<Value, CoreError> {
    match force_at(cx, stored.clone(), rec)? {
        taken @ (Value::Ctor(_, _) | Value::Tuple(_, _)) => {
            project_at(cx, taken, number, name, rec)
        }
        _ => Err(CoreError::Malformed),
    }
}

/// Whether the value a cell holds is taken apart, which a path on the
/// permission needs (`lang.md` 2.10).
pub fn state_is_taken_apart(cx: &Cx, state: &Value, rec: u32) -> Result<bool, CoreError> {
    let Some(state) = state_of(cx, state, rec)? else {
        return Ok(false);
    };
    let State::Init(_, stored) = state else {
        return Ok(true);
    };
    Ok(matches!(
        force_at(cx, stored, rec)?,
        Value::Ctor(_, _) | Value::Tuple(_, _)
    ))
}

// ---- the permissions over the fields, joined again --------------------------

/// The type of the permission over a whole record, from the types of the
/// permissions over its fields (`lang.md` 2.10).
///
/// `perms` holds, for each field that occupies a cell and in field order, the
/// number of that field and the type its permission has. Every one of them
/// must be a permission over that field of this very cell, at one part. When
/// every field is initialised the record is initialised again with what the
/// fields hold now; when every field is empty the cell is empty as a whole,
/// which is what frees it.
pub fn whole_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    cell: &Opened,
    perms: &[(u32, Value)],
    rec: u32,
) -> Result<Whole, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    // A record with no field with a cell has no `Join`.
    if perms.is_empty() {
        return Err(CoreError::Malformed);
    }
    let fields = fields_of(cx, levels, depth, &cell.record, next)?.ok_or(CoreError::Malformed)?;
    let mut part: Option<Value> = None;
    let mut states: Vec<(Name, Value)> = Vec::with_capacity(perms.len());
    let mut held: Vec<(u32, Value, Value)> = Vec::with_capacity(perms.len());
    let cells: Vec<&MemoryField> = fields.iter().filter(|field| field.cell).collect();
    if cells.len() != perms.len() {
        return Err(CoreError::Malformed);
    }
    for (field, (number, ty)) in cells.iter().zip(perms) {
        if field.number != *number {
            return Err(CoreError::Malformed);
        }
        // A field that occupies a cell and has no path is named by no
        // permission (`lang.md` 2.10), so there is nothing to join it from.
        let declared = field.path().ok_or(CoreError::Malformed)?.clone();
        let forced = force_at(cx, ty.clone(), next)?;
        let Some(Memory::Permission(over)) = memory_of(cx, &forced) else {
            return Err(CoreError::Malformed);
        };
        // `perm.field` is a permission over a cell of the field's declared
        // type (`lang.md` 2.10), whatever state that cell is in.
        if !same(cx, levels, depth, &over.record, &declared, next)? {
            return Err(CoreError::Malformed);
        }
        // The permission has to be over this field of this cell.
        let address = project_at(cx, cell.ptr.clone(), field.number, field.name, next)?;
        if !same(cx, levels, depth, &over.ptr, &address, next)? {
            return Err(CoreError::Malformed);
        }
        match &part {
            None => part = Some(over.part.clone()),
            Some(had) => {
                if !same(cx, levels, depth, had, &over.part, next)? {
                    return Err(CoreError::Malformed);
                }
            }
        }
        states.push((field.name, over.state.clone()));
        held.push((field.number, over.record.clone(), over.state.clone()));
    }
    let part = part.ok_or(CoreError::Malformed)?;
    let Some(state) = state_of(cx, &cell.state, next)? else {
        return Err(CoreError::Malformed);
    };
    let mut written = Vec::with_capacity(held.len());
    let mut empty = 0;
    for (number, record, held_state) in &held {
        match state_of(cx, held_state, next)? {
            Some(State::Uninit(_)) => empty += 1,
            Some(State::Init(_, value)) => written.push((*number, record.clone(), value)),
            None => return Err(CoreError::Malformed),
        }
    }
    // A permission over an initialised record whose every field was cleared is
    // empty as a whole, whatever it held before (`lang.md` 2.10).
    if empty == held.len() {
        let ctor = empty_state(cx)?;
        return Ok(Whole::Type(permission_type(
            cx,
            &Cell {
                record: cell.record.clone(),
                ptr: cell.ptr.clone(),
                state: at_type(ctor, &cell.record, None),
                part,
            },
        )?));
    }
    // A field that holds a value and a field that was cleared make no
    // permission over the record at all.
    if empty > 0 {
        return Ok(Whole::Mixed(states));
    }
    // Every field is initialised, so the record is the value it held with the
    // fields that have a cell replaced by what they hold now.
    let State::Init(ctor, stored) = state else {
        return Err(CoreError::Malformed);
    };
    match stored_again(cx, levels, depth, cell, &written, &stored, next)? {
        Ok(value) => Ok(Whole::Type(permission_type(
            cx,
            &Cell {
                record: cell.record.clone(),
                ptr: cell.ptr.clone(),
                state: at_type(ctor, &cell.record, Some(value)),
                part,
            },
        )?)),
        Err(does_not_fit) => Ok(Whole::DoesNotFit(Box::new(does_not_fit))),
    }
}

/// The value a cell holds once the fields with a cell hold what their
/// permissions say. The fields with no cell stay as they were, and their types
/// have to fit under the new ones (`lang.md` 2.10).
fn stored_again(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    cell: &Opened,
    written: &[(u32, Value, Value)],
    stored: &Value,
    rec: u32,
) -> Result<Result<Value, DoesNotFit>, CoreError> {
    let Some(shape) = shape_of(cx, &cell.record, rec)? else {
        return Err(CoreError::Malformed);
    };
    let taken = force_at(cx, stored.clone(), rec)?;
    let mut env = shape.env.clone();
    let mut old = shape.env.clone();
    let mut values = Vec::with_capacity(shape.binders.len());
    for (at, binder) in shape.binders.iter().enumerate() {
        let number = count(at);
        let wanted = eval_at(cx, &env, binder.ty, rec)?;
        let before = eval_at(cx, &old, binder.ty, rec)?;
        let held = stored_field(cx, &taken, number, binder.name, rec)?;
        let (value, found) = match written.iter().find(|(had, _, _)| *had == number) {
            Some((_, ty, value)) => (value.clone(), ty.clone()),
            None => (held.clone(), before),
        };
        if !same(cx, levels, depth, &found, &wanted, rec)? {
            return Ok(Err(DoesNotFit {
                number,
                name: binder.name,
                found,
                wanted,
            }));
        }
        env = env.push(value.clone());
        old = old.push(held);
        values.push(value);
    }
    Ok(Ok(shape.value(&cell.record, values)))
}

/// Whether two values are the same, with nothing solved: the parts of a
/// permission are values of the scope it stands in, and no unknown of them is
/// settled here.
fn same(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    left: &Value,
    right: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let answer = convert_at(cx, levels, at, left, right, &mut NoSolving, rec)?;
    Ok(matches!(answer, Conv::Equal))
}

// ---- the state of a cell ----------------------------------------------------

/// What a cell holds, as `lang.md` 2.10 reads it: the cell is empty, or it
/// holds a value.
enum State {
    /// `uninit`, by the constructor that says so.
    Uninit(CtorId),
    /// `init(value)`, by the constructor that says so.
    Init(CtorId, Value),
}

/// The state of a cell, or `None` when it is in neither of the two forms: a
/// variable, a call, anything the program has not taken apart.
///
/// The state stands at `CellState(T)`, whose one parameter is the type of the
/// value: `uninit` takes that parameter alone and `init` takes the value after
/// it. Both are known by name, as `CellState` itself is (`lang.md` 2.10): a
/// type of one parameter with one empty constructor and one of a single field
/// is a shape many declarations have, and only these are the state of a cell.
fn state_of(cx: &Cx, state: &Value, rec: u32) -> Result<Option<State>, CoreError> {
    let Value::Ctor(id, args) = force_at(cx, state.clone(), rec)? else {
        return Ok(None);
    };
    let builtins = cx.signature().builtins();
    if builtins.uninit == Some(id) && args.len() == 1 {
        return Ok(Some(State::Uninit(id)));
    }
    if builtins.init == Some(id)
        && args.len() == 2
        && let Some(stored) = args.get(1)
    {
        return Ok(Some(State::Init(id, stored.clone())));
    }
    Ok(None)
}

/// The constructor that says a cell is empty, which is the `uninit` of
/// `memory.lus` (`lang.md` 2.10).
fn empty_state(cx: &Cx) -> Result<CtorId, CoreError> {
    cx.signature().builtins().uninit.ok_or(CoreError::BadId)
}

/// A state at the type of one value: the constructor applied to that type and
/// to the value, when it takes one.
fn at_type(ctor: CtorId, record: &Value, value: Option<Value>) -> Value {
    let mut args = vec![record.clone()];
    args.extend(value);
    Value::Ctor(ctor, Args::from(args))
}

// ---- the fields as the record declares them ---------------------------------

/// One field of a record, read as the record declares it.
struct Written {
    number: u32,
    name: Name,
    mark: Mark,
    /// Its type, or the earlier field it mentions. A field that mentions one
    /// has no path: an address does not say what that field holds.
    ty: Result<Value, NoPath>,
    /// Its type with the fields before it standing for variables, which is
    /// what the size judgment reads.
    declared: Value,
}

/// The fields of a record type or of a tuple type: their binders and the
/// environment the first of them stands in.
struct Shape {
    binders: Vec<Binder>,
    env: Env,
    /// The constructor of a record type, and `None` for a tuple type.
    ctor: Option<CtorId>,
    /// How many parameters the environment holds in front of the fields.
    params: usize,
}

impl Shape {
    /// The value of the record from its fields: the constructor applied to the
    /// parameters and then the fields, or the tuple of them.
    fn value(&self, record: &Value, fields: Vec<Value>) -> Value {
        match self.ctor {
            Some(ctor) => {
                let mut args: Vec<Value> = match record {
                    Value::TypeCon(_, given) => given.iter().take(self.params).cloned().collect(),
                    _ => Vec::new(),
                };
                args.extend(fields);
                Value::Ctor(ctor, Args::from(args))
            }
            None => Value::Tuple(Lazy::ready(record.clone()), Args::from(fields)),
        }
    }
}

/// The fields of the record a cell holds, as it declares them (`lang.md`
/// 2.10). `None` when the type is neither a tuple type nor a type with one
/// constructor that refines no index.
fn shape_of(cx: &Cx, record: &Value, rec: u32) -> Result<Option<Shape>, CoreError> {
    match force_at(cx, record.clone(), rec)? {
        Value::TupleTy(closure, _) => {
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            Ok(Some(Shape {
                binders,
                env: closure.env.clone(),
                ctor: None,
                params: 0,
            }))
        }
        Value::TypeCon(id, args) => {
            let Some(only) = the_one_constructor(cx, id)? else {
                return Ok(None);
            };
            let decl = *cx.signature().ctor(only).ok_or(CoreError::BadId)?;
            // A constructor that refines an index says more about the value
            // than an address gives back.
            if !decl.result_indices.is_empty() {
                return Ok(None);
            }
            let params = cx
                .store()
                .telescope_len(cx.signature().type_con(id).ok_or(CoreError::BadId)?.params)
                as usize;
            let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
            let binders = cx
                .store()
                .telescope(decl.fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            Ok(Some(Shape {
                binders,
                env: Env::empty().extend(given),
                ctor: Some(only),
                params,
            }))
        }
        _ => Ok(None),
    }
}

/// The one constructor of a type, or `None` when it has another number of
/// them.
fn the_one_constructor(cx: &Cx, id: TypeConId) -> Result<Option<CtorId>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let [only] = decl.ctors[..] else {
        return Ok(None);
    };
    Ok(Some(only))
}

/// Every field of a record, with its type and whether that type mentions an
/// earlier field. `None` when the type holds no fields in memory.
///
/// The fields before a field stand for variables from `fresh` on: an address
/// does not say what they hold, and the type of a field that mentions one is
/// refused for a path.
fn written_fields(
    cx: &Cx,
    record: &Value,
    fresh: Lvl,
    rec: u32,
) -> Result<Option<Vec<Written>>, CoreError> {
    let Some(shape) = shape_of(cx, record, rec)? else {
        return Ok(None);
    };
    let mut env = shape.env.clone();
    let mut fields = Vec::with_capacity(shape.binders.len());
    for (at, binder) in shape.binders.iter().enumerate() {
        let number = count(at);
        let declared = eval_at(cx, &env, binder.ty, rec)?;
        let ty = match mentions(cx, binder.ty, 0, number, rec)? {
            Some(ix) => {
                let earlier = number.saturating_sub(1).saturating_sub(ix);
                let name = shape
                    .binders
                    .get(earlier as usize)
                    .map_or(binder.name, |had| had.name);
                Err(NoPath::Dependent(earlier, name))
            }
            None => Ok(declared.clone()),
        };
        fields.push(Written {
            number,
            name: binder.name,
            mark: binder.mark_shim(),
            ty,
            declared,
        });
        env = env.push(Value::var(Lvl(fresh.0.saturating_add(number))));
    }
    Ok(Some(fields))
}

/// One field of a record, as it declares it.
fn one_field(cx: &Cx, record: &Value, number: u32, rec: u32) -> Result<Written, CoreError> {
    let fields = written_fields(cx, record, NOWHERE, rec)?.ok_or(CoreError::Malformed)?;
    fields
        .into_iter()
        .nth(number as usize)
        .ok_or(CoreError::Malformed)
}

/// Where the variables of the fields stand when the caller has no scope of
/// its own: past every binder a run can hold. A caller that reads only the
/// type of a field with a path never meets one of them.
const NOWHERE: Lvl = Lvl(u32::MAX / 2);

/// The index of the first variable of `skip .. skip + count` a term mentions,
/// counted from `skip`, or `None` when it mentions none of them.
fn mentions(
    cx: &Cx,
    term: TermId,
    skip: u32,
    how_many: u32,
    rec: u32,
) -> Result<Option<u32>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if how_many == 0 {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        // The memory terms of `lang.md` 2.10 and `const` are not checked here yet.
        Term::Array(..)
        | Term::Ref(..)
        | Term::Mut(..)
        | Term::Lend(..)
        | Term::Read(_)
        | Term::Write(..)
        | Term::Val(_)
        | Term::List(..)
        | Term::Repeat(..)
        | Term::Const(..) => Err(CoreError::Malformed),
        Term::Var(Ix(ix)) => {
            let found = ix >= skip && ix < skip.saturating_add(how_many);
            Ok(found.then(|| ix.saturating_sub(skip)))
        }
        // The goal of a decided hole is closed (`lang.md` 3.1), so it mentions
        // nothing of the scope it stands in.
        Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_)
        | Term::Decided(_) => Ok(None),
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            if let Some(found) = in_telescope(cx, telescope, skip, how_many, next)? {
                return Ok(Some(found));
            }
            let len = cx.store().telescope_len(telescope);
            mentions(cx, body, skip.saturating_add(len), how_many, next)
        }
        Term::TupleTy(telescope, _) => in_telescope(cx, telescope, skip, how_many, next),
        Term::App(fun, args) => {
            if let Some(found) = mentions(cx, fun, skip, how_many, next)? {
                return Ok(Some(found));
            }
            in_terms(cx, cx.store().terms(args), skip, how_many, next)
        }
        Term::Tuple(ty, fields) => {
            if let Some(found) = mentions(cx, ty, skip, how_many, next)? {
                return Ok(Some(found));
            }
            in_terms(cx, cx.store().terms(fields), skip, how_many, next)
        }
        Term::Proj(base, _, _) => mentions(cx, base, skip, how_many, next),
        Term::Let(id) => {
            let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
            for part in [data.ty, data.value] {
                if let Some(found) = mentions(cx, part, skip, how_many, next)? {
                    return Ok(Some(found));
                }
            }
            mentions(cx, data.body, skip.saturating_add(1), how_many, next)
        }
        Term::Match(id) => {
            let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
            if let Some(found) = mentions(cx, data.scrutinee, skip, how_many, next)? {
                return Ok(Some(found));
            }
            if let Some(found) = mentions(cx, data.motive, skip.saturating_add(1), how_many, next)?
            {
                return Ok(Some(found));
            }
            for branch in cx.store().branches(data.branches).to_vec() {
                let bound = match branch.ctor {
                    Some(ctor) => {
                        let fields = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
                        cx.store().telescope_len(fields)
                    }
                    None => count(cx.store().names(branch.names).len()),
                };
                let under = skip.saturating_add(bound);
                // The hypotheses stand after the fields, and the body after
                // them (`lang.md` 2.6).
                if let Some(found) = in_telescope(cx, branch.hypotheses, under, how_many, next)? {
                    return Ok(Some(found));
                }
                let under = under.saturating_add(cx.store().telescope_len(branch.hypotheses));
                if let Some(found) = mentions(cx, branch.body, under, how_many, next)? {
                    return Ok(Some(found));
                }
            }
            match data.default {
                Some(body) => mentions(cx, body, skip, how_many, next),
                None => Ok(None),
            }
        }
        Term::Fix(id) => {
            let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
            if let Some(found) = in_telescope(cx, data.telescope, skip, how_many, next)? {
                return Ok(Some(found));
            }
            let len = cx.store().telescope_len(data.telescope);
            let under = skip.saturating_add(len);
            if let Some(found) = mentions(cx, data.result, under, how_many, next)? {
                return Ok(Some(found));
            }
            // The body stands under the binders and then the function itself.
            mentions(cx, data.body, under.saturating_add(1), how_many, next)
        }
        Term::Join(id) => {
            let data = cx.store().join_data(id).ok_or(CoreError::BadId)?;
            for part in [data.record, data.ptr, data.state] {
                if let Some(found) = mentions(cx, part, skip, how_many, next)? {
                    return Ok(Some(found));
                }
            }
            in_terms(cx, cx.store().terms(data.perms), skip, how_many, next)
        }
    }
}

/// The same over the types of a telescope, each under the binders before it.
fn in_telescope(
    cx: &Cx,
    telescope: crate::ids::TelescopeId,
    skip: u32,
    how_many: u32,
    rec: u32,
) -> Result<Option<u32>, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for (at, binder) in binders.iter().enumerate() {
        let under = skip.saturating_add(count(at));
        if let Some(found) = mentions(cx, binder.ty, under, how_many, rec)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// The same over a list of terms that all stand in one scope.
fn in_terms(
    cx: &Cx,
    terms: &[TermId],
    skip: u32,
    how_many: u32,
    rec: u32,
) -> Result<Option<u32>, CoreError> {
    for term in terms {
        if let Some(found) = mentions(cx, *term, skip, how_many, rec)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// A place in a list as the core counts it. A record never has more fields
/// than a `u32` holds.
fn count(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}
