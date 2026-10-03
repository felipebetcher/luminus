//! `Filled` (`lang.md` 3.1, "`Full`"): whether every cell of every array in
//! a value is full. It is what `Full` asks of the value a full content
//! holds, so that a value read whole from a cell has no empty cell in it.
//! It is decided by looking at the type, then at the value:
//!
//! - at a type that holds no array, every value is filled;
//! - at an `Array(U, n)`, the value is the list of the contents of its
//!   cells, and each is `.Init(x)` with `x` filled at `U`. The list is read
//!   as it is written: a list written out, `contents`, `append`,
//!   `replicate`, `take`, `drop` and `update`;
//! - at a tuple type and at a `type`, a value written out is read field by
//!   field, each field in the program at its type;
//! - at `Unaligned(U)`, `pack(x)` is read at `U`;
//! - a fact in scope that says it of the value, or of every value of the
//!   type, answers for what is not written;
//! - a type whose layout is not known, a type variable among them, may
//!   hold an array, and nothing is decided of it.

use crate::class::{Class4, Locals, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, eval_at, force_at, force_at_with};
use crate::ids::{GlobalId, Lvl, Name, Origin, TypeConId};
use crate::integer::{Integer, integer_at};
use crate::level::LevelGraph;
use crate::signature::GlobalKind;
use crate::term::{Binder, Written};
use crate::value::{Elim, Env, Head, UnfoldHead, Value};

/// The most cells one list is read as.
const MAX_CELLS: usize = 1 << 16;

/// What `Filled` says of a type and a value.
#[derive(Clone, Debug)]
pub enum Filled {
    /// Every cell of every array in the value is full.
    Yes,
    /// It is not known, or a cell is empty.
    No(Stops),
}

/// Where a reading stopped, and why.
#[derive(Clone, Debug)]
pub struct Stops {
    /// The fields the reading went into, the outermost first.
    pub path: Vec<Name>,
    /// The cell of the array it stopped at, when its place is known.
    pub cell: Option<u64>,
    /// Why.
    pub why: Why,
}

/// Why a reading stopped.
#[derive(Clone, Debug)]
pub enum Why {
    /// A cell is `.Uninit`.
    Uninit,
    /// This part of the value is not written out, and its type holds an
    /// array: nothing says its cells are full.
    NotWritten(Value, Value),
    /// The layout of this type is not known: it may hold an array.
    Layout(Value),
    /// These cells of an array are not written out: nothing says they are
    /// full.
    Cells(Value),
}

/// A fact in scope that answers for a value that is not written.
#[derive(Clone, Debug)]
pub enum Known {
    /// `Filled(T, value)`.
    Value(Value, Value),
    /// `function (value: T) -> Filled(T, value)`: every value of `T`.
    Every(Value),
}

/// The `T` and the `value` of a type that is `Filled(T, value)`.
pub fn filled_of(cx: &Cx, ty: &Value, rec: u32) -> Result<Option<(Value, Value)>, CoreError> {
    let Some(former) = cx.signature().builtins().filled else {
        return Ok(None);
    };
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
        return Ok(None);
    };
    if id != former {
        return Ok(None);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    Ok(match &args[..] {
        [of, value] => Some((of.clone(), value.clone())),
        _ => None,
    })
}

/// What a hypothesis of this type says, when it is `Filled(T, value)` or
/// `function (value: T) -> Filled(T, value)`. It stands under `depth`
/// binders.
pub fn known_of(cx: &Cx, depth: Lvl, ty: &Value, rec: u32) -> Result<Option<Known>, CoreError> {
    if let Some((of, value)) = filled_of(cx, ty, rec)? {
        return Ok(Some(Known::Value(of, value)));
    }
    let Value::Pi(closure, _) = force_at(cx, ty.clone(), rec)? else {
        return Ok(None);
    };
    let binders = cx.store().telescope(closure.telescope);
    let binders = binders.ok_or(CoreError::BadId)?.to_vec();
    let [binder] = binders.as_slice() else {
        return Ok(None);
    };
    let of = eval_at(cx, &closure.env, binder.ty, rec)?;
    let fresh = Value::var(depth);
    let result = crate::eval::close_body(cx, &closure, std::slice::from_ref(&fresh), rec)?;
    let Some((said, value)) = filled_of(cx, &result, rec)? else {
        return Ok(None);
    };
    let is_binder = matches!(
        force_at(cx, value, rec)?,
        Value::Rigid(Head::Var(level), spine) if level == depth && spine.is_empty()
    );
    if !is_binder {
        return Ok(None);
    }
    // The type the fact names is the one of its binder: it is compared
    // where the fact is read.
    let _ = said;
    Ok(Some(Known::Every(of)))
}

/// Whether `value`, of the type `ty`, is filled. Both stand under `locals`,
/// and so does every fact of `known`.
///
/// `held` says, by level, which variables are held in the program: a value
/// in hand is filled, whatever its type (`lang.md` 2.10).
pub fn filled(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    held: &[bool],
    ty: &Value,
    value: &Value,
    known: &[Known],
) -> Result<Filled, CoreError> {
    let mut read = Read {
        cx,
        levels,
        outer: locals,
        held,
        known,
        path: Vec::new(),
    };
    Ok(match read.value(ty, value, 0)? {
        None => Filled::Yes,
        Some(stops) => Filled::No(stops),
    })
}

/// Whether a type that stands under `locals` holds an array at any depth,
/// in a field in the program. `None` where its layout is not known.
pub fn holds_array(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Option<bool>, CoreError> {
    let mut walk = Types {
        outer: locals,
        inner: Vec::new(),
        formers: Vec::new(),
        levels,
    };
    walk.holds(cx, ty.clone(), 0)
}

/// A walk over a type, through the fields in the program.
struct Types<'a> {
    outer: Locals<'a>,
    /// The type of each field the walk opened.
    inner: Vec<Option<Value>>,
    /// The formers whose fields the walk is reading, with their arguments.
    formers: Vec<(TypeConId, Vec<Value>)>,
    levels: &'a mut LevelGraph,
}

impl Types<'_> {
    fn level(&self) -> Lvl {
        let opened = u32::try_from(self.inner.len()).unwrap_or(u32::MAX);
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn type_of(&self, level: Lvl) -> Option<Value> {
        match level.0.checked_sub(self.outer.depth()) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned().flatten(),
        }
    }

    fn class(&self, cx: &Cx, ty: &Value) -> Result<Class4, CoreError> {
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        class_of(cx, seen, ty)
    }

    /// Whether two arguments of a former are the same.
    fn same(&mut self, cx: &mut Cx, one: &Value, other: &Value) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: self.level(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    fn holds(&mut self, cx: &mut Cx, ty: Value, rec: u32) -> Result<Option<bool>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(cx, ty, rec)?;
        match integer_at(cx, &forced, rec)? {
            Integer::Closed(_) => return Ok(Some(false)),
            Integer::Open => return Ok(None),
            Integer::Other => {}
        }
        let builtins = *cx.signature().builtins();
        match &forced {
            // A code address.
            Value::Pi(..) => Ok(Some(false)),
            Value::Array(..) => Ok(Some(true)),
            Value::TupleTy(closure, _) => {
                let binders = cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                self.fields(cx, &binders, closure.env.clone(), next)
            }
            Value::TypeCon(id, args) => {
                // The former met again at the same arguments adds nothing
                // to what its fields hold. At other arguments it is another
                // type, read no further here: nothing is decided of it.
                let before = self
                    .formers
                    .iter()
                    .find(|(former, _)| former == id)
                    .map(|(_, before)| before.clone());
                if let Some(before) = before {
                    let mut same = before.len() == args.len();
                    for (one, other) in before.iter().zip(args.iter()) {
                        same = same && self.same(cx, one, other)?;
                    }
                    return Ok(if same { Some(false) } else { None });
                }
                let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let params = cx.store().telescope_len(decl.params) as usize;
                let ctors = decl.ctors.clone();
                let Some(given) = args.get(..params) else {
                    return Ok(None);
                };
                let env = Env::empty().extend(given.iter().cloned());
                self.formers.push((*id, args.to_vec()));
                let mut found = Some(false);
                for ctor in &ctors {
                    let fields = cx
                        .signature()
                        .ctor(*ctor)
                        .and_then(|decl| cx.store().telescope(decl.fields))
                        .ok_or(CoreError::BadId)?
                        .to_vec();
                    match self.fields(cx, &fields, env.clone(), next)? {
                        Some(false) => {}
                        Some(true) => {
                            found = Some(true);
                            break;
                        }
                        None => found = None,
                    }
                }
                self.formers.pop();
                Ok(found)
            }
            Value::Rigid(Head::Global(id), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [] => &[],
                    [Elim::App(args)] => args,
                    _ => return Ok(None),
                };
                match args {
                    [_, _] if builtins.array == Some(*id) => Ok(Some(true)),
                    [of] if builtins.unaligned == Some(*id) => self.holds(cx, of.clone(), next),
                    // A declared type: a word, a byte, an address, or a
                    // type with no bytes. A definition that stays a name
                    // has no layout that is known (`lang.md` 3.1).
                    _ => match cx.signature().global(*id).map(|decl| decl.kind) {
                        Some(GlobalKind::Extern) => Ok(Some(false)),
                        _ => Ok(None),
                    },
                }
            }
            _ => Ok(None),
        }
    }

    fn fields(
        &mut self,
        cx: &mut Cx,
        binders: &[Binder],
        mut env: Env,
        rec: u32,
    ) -> Result<Option<bool>, CoreError> {
        let before = self.inner.len();
        let mut found = Some(false);
        for binder in binders {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(cx, &ty)?,
            };
            if !matches!(class, Class4::Zero | Class4::Tracked) {
                match self.holds(cx, ty.clone(), rec)? {
                    Some(false) => {}
                    Some(true) => {
                        found = Some(true);
                        break;
                    }
                    None => found = None,
                }
            }
            env = env.push(Value::var(self.level()));
            self.inner.push(Some(ty));
        }
        self.inner.truncate(before);
        Ok(found)
    }
}

/// Whether a value is one the program has in hand (`lang.md` 2.10): a
/// variable held in the program, as `held` says by level, or a field in the
/// program of one. An array in hand is `n` values, so every cell of it is
/// full.
pub fn in_hand(
    cx: &Cx,
    locals: Locals<'_>,
    held: &dyn Fn(Lvl) -> bool,
    value: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let Value::Rigid(Head::Var(level), spine) =
        force_at_with(cx, value.clone(), rec, Unfolding::No)?
    else {
        return Ok(false);
    };
    if !held(level) {
        return Ok(false);
    }
    let Some(mut ty) = locals.type_of(level) else {
        return Ok(false);
    };
    let mut base = Value::Rigid(Head::Var(level), Vec::new());
    for elim in &spine {
        let Elim::Proj(field, name) = elim else {
            return Ok(false);
        };
        let at = *field as usize;
        let (binders, env) = match force_at(cx, ty.clone(), rec)? {
            Value::TupleTy(closure, _) => {
                let binders = cx.store().telescope(closure.telescope);
                (
                    binders.ok_or(CoreError::BadId)?.to_vec(),
                    closure.env.clone(),
                )
            }
            Value::TypeCon(id, args) => {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let params = cx.store().telescope_len(decl.params) as usize;
                let [ctor] = decl.ctors.as_slice() else {
                    return Ok(false);
                };
                let fields = cx
                    .signature()
                    .ctor(*ctor)
                    .and_then(|decl| cx.store().telescope(decl.fields))
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let Some(given) = args.get(..params) else {
                    return Ok(false);
                };
                (fields, Env::empty().extend(given.iter().cloned()))
            }
            _ => return Ok(false),
        };
        let Some(binder) = binders.get(at) else {
            return Ok(false);
        };
        let mut env = env;
        for (number, earlier) in binders.iter().take(at).enumerate() {
            let number = u32::try_from(number).map_err(|_| CoreError::Malformed)?;
            env = env.push(crate::eval::project(
                cx,
                base.clone(),
                number,
                earlier.name,
            )?);
        }
        let field_ty = eval_at(cx, &env, binder.ty, rec)?;
        let class = match binder.written {
            Written::Ghost => Class4::Zero,
            Written::Tracked => Class4::Tracked,
            Written::Once | Written::None => class_of(cx, locals, &field_ty)?,
        };
        if matches!(class, Class4::Zero | Class4::Tracked) {
            return Ok(false);
        }
        base = crate::eval::project(cx, base, *field, *name)?;
        ty = field_ty;
    }
    Ok(true)
}

/// A global applied to its arguments, folded or not.
fn call_of(value: &Value) -> Option<(GlobalId, &[Value])> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    match spine.as_slice() {
        [Elim::App(args)] => Some((id, args)),
        _ => None,
    }
}

/// One reading of a value at a type.
struct Read<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    outer: Locals<'a>,
    held: &'a [bool],
    known: &'a [Known],
    path: Vec<Name>,
}

impl Read<'_> {
    fn same(&mut self, one: &Value, other: &Value) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: Lvl(self.outer.depth()),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    fn stops(&self, why: Why) -> Option<Stops> {
        Some(Stops {
            path: self.path.clone(),
            cell: None,
            why,
        })
    }

    /// Whether a fact in scope says it of this value.
    fn assumed(&mut self, ty: &Value, value: &Value) -> Result<bool, CoreError> {
        for fact in self.known {
            let said = match fact {
                Known::Value(of, held) => self.same(of, ty)? && self.same(held, value)?,
                Known::Every(of) => self.same(of, ty)?,
            };
            if said {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a fact in scope says it of an array that is this list of
    /// cells of `elem`. It is stated at an array of `elem`: at another type
    /// it says nothing of these cells.
    fn assumed_cells(&mut self, elem: &Value, list: &Value) -> Result<bool, CoreError> {
        let array = self.cx.signature().builtins().array;
        for fact in self.known {
            let Known::Value(of, held) = fact else {
                continue;
            };
            let of = match force_at(self.cx, of.clone(), 0)? {
                Value::Array(parts) => parts.0.clone(),
                Value::Rigid(Head::Global(id), spine) if array == Some(id) => {
                    match spine.as_slice() {
                        [Elim::App(args)] => match &args[..] {
                            [of, _] => of.clone(),
                            _ => continue,
                        },
                        _ => continue,
                    }
                }
                _ => continue,
            };
            if self.same(held, list)? && self.same(&of, elem)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn class(&self, ty: &Value) -> Result<Class4, CoreError> {
        class_of(self.cx, self.outer, ty)
    }

    /// Where the reading of `value: ty` stops, or `None` when it is filled.
    fn value(&mut self, ty: &Value, value: &Value, rec: u32) -> Result<Option<Stops>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match holds_array(self.cx, self.levels, self.outer, ty)? {
            Some(false) => return Ok(None),
            Some(true) => {}
            None => {
                if self.assumed(ty, value)? {
                    return Ok(None);
                }
                return Ok(self.stops(Why::Layout(ty.clone())));
            }
        }
        if self.assumed(ty, value)?
            || in_hand(
                self.cx,
                self.outer,
                &|level: Lvl| self.held.get(level.0 as usize) == Some(&true),
                value,
                rec,
            )?
        {
            return Ok(None);
        }
        let builtins = *self.cx.signature().builtins();
        let forced = force_at(self.cx, ty.clone(), rec)?;
        let unwritten = |read: &Self| Ok(read.stops(Why::NotWritten(value.clone(), ty.clone())));
        match &forced {
            Value::Array(parts) => {
                let elem = parts.0.clone();
                self.cells(&elem, value.clone(), &mut 0, next)
            }
            Value::Rigid(Head::Global(id), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [Elim::App(args)] => args,
                    _ => return unwritten(self),
                };
                match args {
                    [elem, _] if builtins.array == Some(*id) => {
                        self.cells(&elem.clone(), value.clone(), &mut 0, next)
                    }
                    [of] if builtins.unaligned == Some(*id) => {
                        let made = force_at_with(self.cx, value.clone(), rec, Unfolding::No)?;
                        match call_of(&made) {
                            Some((pack, [_, item])) if builtins.pack == Some(pack) => {
                                self.value(&of.clone(), &item.clone(), next)
                            }
                            _ => unwritten(self),
                        }
                    }
                    _ => unwritten(self),
                }
            }
            Value::TupleTy(closure, _) => {
                let Value::Tuple(_, values) = force_at(self.cx, value.clone(), rec)? else {
                    return unwritten(self);
                };
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                if binders.len() != values.len() {
                    return unwritten(self);
                }
                self.fields(&binders, closure.env.clone(), &values, next)
            }
            Value::TypeCon(id, args) => {
                let Value::Ctor(ctor, values) = force_at(self.cx, value.clone(), rec)? else {
                    return unwritten(self);
                };
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.params) as usize;
                let fields = self
                    .cx
                    .signature()
                    .ctor(ctor)
                    .and_then(|decl| self.cx.store().telescope(decl.fields))
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let (Some(given), Some(values)) = (args.get(..params), values.get(params..)) else {
                    return unwritten(self);
                };
                if values.len() != fields.len() {
                    return unwritten(self);
                }
                let env = Env::empty().extend(given.iter().cloned());
                self.fields(&fields, env, values, next)
            }
            _ => unwritten(self),
        }
    }

    /// The fields of a value written out, each field in the program at its
    /// type.
    fn fields(
        &mut self,
        binders: &[Binder],
        mut env: Env,
        values: &[Value],
        rec: u32,
    ) -> Result<Option<Stops>, CoreError> {
        for (binder, value) in binders.iter().zip(values) {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            env = env.push(value.clone());
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(&ty)?,
            };
            if matches!(class, Class4::Zero | Class4::Tracked) {
                continue;
            }
            self.path.push(binder.name);
            let stops = self.value(&ty, value, rec)?;
            self.path.pop();
            if stops.is_some() {
                return Ok(stops);
            }
        }
        Ok(None)
    }

    /// The cells of an array, a list of contents of `elem`. `at` is the
    /// place of the next cell, as far as it is known.
    fn cells(
        &mut self,
        elem: &Value,
        list: Value,
        at: &mut u64,
        rec: u32,
    ) -> Result<Option<Stops>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        let mut list = list;
        let mut steps = 0usize;
        loop {
            steps = steps.saturating_add(1);
            if steps > MAX_CELLS {
                return Ok(self.stops(Why::Cells(list)));
            }
            let folded = force_at_with(self.cx, list.clone(), 0, Unfolding::No)?;
            if let Some((id, args)) = call_of(&folded) {
                let id = Some(id);
                match args {
                    // Every cell is full, of a value of the list.
                    [_, items] if id == builtins.contents => {
                        return self.items(elem, items.clone(), next);
                    }
                    [_, left, right] if id == builtins.append => {
                        let stops = self.cells(elem, left.clone(), at, next)?;
                        if stops.is_some() {
                            return Ok(stops);
                        }
                        list = right.clone();
                        continue;
                    }
                    [_, times, item] if id == builtins.replicate => {
                        let none = matches!(
                            force_at(self.cx, times.clone(), 0)?,
                            Value::Nat(number) if number == 0u8.into()
                        );
                        if none {
                            return Ok(None);
                        }
                        return self.content(elem, &item.clone(), *at, next);
                    }
                    [_, _, cells] if id == builtins.take || id == builtins.drop => {
                        list = cells.clone();
                        continue;
                    }
                    [_, cells, _, cell] if id == builtins.update => {
                        let stops = self.content(elem, &cell.clone(), *at, next)?;
                        if stops.is_some() {
                            return Ok(stops);
                        }
                        list = cells.clone();
                        continue;
                    }
                    _ => {}
                }
            }
            // A fact in scope says it of these cells.
            if self.assumed_cells(elem, &folded)? {
                return Ok(None);
            }
            if let Value::Unfold(_, _, work) = &folded {
                list = work.get(self.cx, 0)?;
                continue;
            }
            match force_at(self.cx, folded.clone(), 0)? {
                Value::Ctor(id, args) if builtins.nil == Some(id) && args.len() <= 1 => {
                    return Ok(None);
                }
                Value::Ctor(id, args) if builtins.cons == Some(id) => {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let stops = self.content(elem, head, *at, next)?;
                    if stops.is_some() {
                        return Ok(stops);
                    }
                    *at = at.saturating_add(1);
                    list = tail.clone();
                }
                _ => return Ok(self.stops(Why::Cells(folded))),
            }
        }
    }

    /// One cell: `.Init(x)` with `x` filled.
    fn content(
        &mut self,
        elem: &Value,
        content: &Value,
        at: u64,
        rec: u32,
    ) -> Result<Option<Stops>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, content.clone(), 0)? {
            Value::Ctor(id, _) if builtins.uninit == Some(id) => Ok(Some(Stops {
                path: self.path.clone(),
                cell: Some(at),
                why: Why::Uninit,
            })),
            Value::Ctor(id, args) if builtins.init == Some(id) => match args.last() {
                Some(item) => self.value(elem, item, rec),
                None => Ok(self.stops(Why::Cells(content.clone()))),
            },
            _ => Ok(Some(Stops {
                path: self.path.clone(),
                cell: Some(at),
                why: Why::Cells(content.clone()),
            })),
        }
    }

    /// A list of values of `elem`: each is filled. Where `elem` holds no
    /// array every value is, and so where a fact says it of every value of
    /// `elem`.
    fn items(&mut self, elem: &Value, items: Value, rec: u32) -> Result<Option<Stops>, CoreError> {
        if holds_array(self.cx, self.levels, self.outer, elem)? == Some(false) {
            return Ok(None);
        }
        // A fact says it of every value of the type, written out or not.
        for fact in self.known {
            if let Known::Every(of) = fact
                && self.same(of, elem)?
            {
                return Ok(None);
            }
        }
        let builtins = *self.cx.signature().builtins();
        let mut items = items;
        let mut steps = 0usize;
        loop {
            steps = steps.saturating_add(1);
            if steps > MAX_CELLS {
                return Ok(self.stops(Why::NotWritten(items, elem.clone())));
            }
            match force_at(self.cx, items.clone(), 0)? {
                Value::Ctor(id, args) if builtins.nil == Some(id) && args.len() <= 1 => {
                    return Ok(None);
                }
                Value::Ctor(id, args) if builtins.cons == Some(id) => {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let stops = self.value(elem, head, rec)?;
                    if stops.is_some() {
                        return Ok(stops);
                    }
                    items = tail.clone();
                }
                _ => return Ok(self.stops(Why::NotWritten(items, elem.clone()))),
            }
        }
    }
}
