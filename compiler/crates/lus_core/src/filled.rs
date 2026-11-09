//! `Filled` (`lang.md` 3.1, "`Full`"): whether every cell of every array in
//! a value is full. It is what `Full` asks of the value a full content
//! holds, so that a value read whole from a cell has no empty cell in it.
//! It is decided by looking at the type, then at the value:
//!
//! - at a type that holds no array, every value is filled;
//! - at an `Array(U, n)`, the value is the list of the contents of its
//!   cells, and each is `.Initialized(x)` with `x` filled at `U`. The list is read
//!   as it is written: a list written out, `contents`, `append`,
//!   `replicate`, `take`, `drop` and `update`. Under `update` the list is
//!   still an array of that type, and one in hand is full;
//! - `nth(items, i, ..)`, an element of a list at an index that may not be
//!   known, is filled when every value of `items` is, read as `contents`
//!   reads them;
//! - at a tuple type and at a `type`, a value written out is read field by
//!   field, each field in the program at its type;
//! - at `Unaligned(U)`, `pack(x)` is read at `U`;
//! - a fact in scope that says it of the value, or of every value of the
//!   type, answers for what is not written;
//! - a type whose layout is not known, a type variable among them, may
//!   hold an array, and nothing is decided of it.
//!
//! `Filled` is a definition of the prelude over `layout` and `rep`. Where
//! the reading says yes, it writes the proof the reading amounts to, from
//! the lemmas of the prelude: `value_without_array_is_filled` with `.Reflexivity` at a type whose
//! layout holds no array, a lemma for each form of a list of cells, the
//! fields of a value written out as a tuple of their proofs, a fact in
//! scope, and `held` of a value in hand. The kernel checks that proof.

use crate::class::{Class4, Locals, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{Cx, Unfolding, eval_at, force_at, force_at_with};
use crate::integer::{Integer, integer_at};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote};
use crate::region::Region;
use crate::value::{Closure, Elim, Env, Head, Lazy, Spine, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, Name, Origin, TypeConId};
use lus_term::library;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, PiClass, Unfold, Written};

/// The most cells one list is read as.
const MAX_CELLS: usize = 1 << 16;

/// What `Filled` says of a type and a value.
#[derive(Clone, Debug)]
pub enum Filled<'r> {
    /// Every cell of every array in the value is full: the proof of it.
    Yes(Value<'r>),
    /// It is not known, or a cell is empty.
    No(Stops<'r>),
}

/// Where a reading stopped, and why.
///
/// # Invariants
///
/// `path` lists the fields the reading entered, outermost first, and `cell` is
/// the place of the cell it stopped at only when that place is known.
///
/// # Called by
///
/// [`filled`].
#[derive(Clone, Debug)]
pub struct Stops<'r> {
    /// The fields the reading went into, the outermost first.
    pub path: Vec<Name>,
    /// The cell of the array it stopped at, when its place is known.
    pub cell: Option<u64>,
    /// Why.
    pub why: Why<'r>,
}

/// Why a reading stopped.
#[derive(Clone, Debug)]
pub enum Why<'r> {
    /// A cell is `.Uninitialized`.
    Uninit,
    /// This part of the value is not written out, and its type holds an
    /// array: nothing says its cells are full.
    NotWritten(Value<'r>, Value<'r>),
    /// The layout of this type is not known: it may hold an array, or it is
    /// a tuple type or a `type` whose layout does not compute, which a value
    /// written out is not read through (`lang.md` 3.1).
    Layout(Value<'r>),
    /// These cells of an array are not written out: nothing says they are
    /// full.
    Cells(Value<'r>),
}

/// A fact in scope that answers for a value that is not written, with its
/// proof.
#[derive(Clone, Debug)]
pub enum Known<'r> {
    /// `Filled(T, value)`.
    Value(Value<'r>, Value<'r>, Value<'r>),
    /// `function (value: T) -> Filled(T, value)`: every value of `T`.
    Every(Value<'r>, Value<'r>),
}

/// The `T` and the `value` of a type that is `Filled(T, value)`.
///
/// # Cost
///
/// One [`force_at_with`] of `ty` without unfolding, and a read of its spine.
/// Nothing is walked.
///
/// # Called by
///
/// [`known_of`].
pub fn filled_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    let Some(former) = cx
        .signature()
        .builtins()
        .global(library::Known::PreludeFilled)
    else {
        return Ok(None);
    };
    // `Filled` is a definition, so the goal is read as it is written.
    let (id, spine) = match force_at_with(cx, *ty, rec, Unfolding::No)? {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => (id, spine),
        _ => return Ok(None),
    };
    if id != former {
        return Ok(None);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    Ok(match &args[..] {
        [of, value] => Some((*of, *value)),
        _ => None,
    })
}

/// What a hypothesis of this type says, when it is `Filled(T, value)` or
/// `function (value: T) -> Filled(T, value)`, with `proof`, the hypothesis.
/// It stands under `depth` binders.
///
/// # Cost
///
/// One [`filled_of`] of `ty`. For a function type it also forces `ty`, evaluates
/// the type of the binder, closes the body once under a fresh variable, and calls
/// [`filled_of`] and [`force_at`] on the result. No part of a value is walked.
///
/// # Called by
///
/// `lus_elab::holes::Decide::filled_hole`, `lus_elab::holes::Decide::kept_hole`:
/// once for each fact in scope.
pub fn known_of<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    ty: &Value<'r>,
    proof: &Value<'r>,
    rec: u32,
) -> Result<Option<Known<'r>>, CoreError> {
    if let Some((of, value)) = filled_of(cx, ty, rec)? {
        return Ok(Some(Known::Value(of, value, *proof)));
    }
    let Value::Pi(closure, _) = force_at(cx, *ty, rec)? else {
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
    Ok(Some(Known::Every(of, *proof)))
}

/// Whether `value`, of the type `ty`, is filled. Both stand under `locals`,
/// and so does every fact of `known`.
///
/// `held` says, by level, which variables are held in the program: a value
/// in hand is filled, whatever its type (`lang.md` 2.10).
///
/// # Cost
///
/// First one evaluation of `Filled` of `ty` and `value`, forced, which runs the
/// layout of the type in the prelude. If that does not settle it, one reading of
/// the value at the type. The reading visits each part of the value that is
/// written out. At every part it calls [`holds_array`], which walks the type of
/// that part whole, so a type is walked again at each part below it and a deep
/// value costs its depth times the size of its type. It also makes two
/// conversions for each fact in `known`, and one [`in_hand`]. A list of cells is
/// read at most [`MAX_CELLS`] steps, and each cell is read in turn. The
/// reading is bounded by [`MAX_DEPTH`].
///
/// # Called by
///
/// [`crate::valid::kept`], `lus_elab::holes::Decide::filled_hole`.
pub fn filled<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    held: &[bool],
    ty: &Value<'r>,
    value: &Value<'r>,
    known: &[Known<'r>],
) -> Result<Filled<'r>, CoreError> {
    if let Some(proof) = by_computation(cx, ty, value)? {
        return Ok(Filled::Yes(proof));
    }
    let Some(steps) = Steps::new(cx) else {
        return Ok(Filled::No(Stops {
            path: Vec::new(),
            cell: None,
            why: Why::Layout(*ty),
        }));
    };
    let mut read = Read {
        cx,
        levels,
        outer: locals,
        held,
        known,
        path: Vec::new(),
        steps,
    };
    Ok(match read.value(ty, value, 0)? {
        Ok(proof) => Filled::Yes(proof),
        Err(stops) => Filled::No(*stops),
    })
}

/// The proof of `Filled(ty, value)` where it computes to a type of one
/// constructor with no field, as `Filled` of a scalar computes to `Unit`:
/// that constructor.
fn by_computation<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(filled) = cx
        .signature()
        .builtins()
        .global(library::Known::PreludeFilled)
    else {
        return Ok(None);
    };
    let head = crate::make::global_value(cx, filled)?;
    let goal = crate::eval::apply(cx, head, cx.region().run([*ty, *value]))?;
    let Value::TypeCon(id, args, ..) = force_at(cx, goal, 0)? else {
        return Ok(None);
    };
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(decl.own_params) as usize;
    let [ctor] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let fields = cx.signature().ctor(*ctor).map(|decl| decl.own_fields);
    let empty = fields.is_some_and(|fields| cx.store().telescope_len(fields) == 0);
    let indices = cx.store().telescope_len(decl.own_indices);
    if !empty || indices != 0 {
        return Ok(None);
    }
    let given = args.get(..params).unwrap_or(&[]).to_vec();
    Ok(Some(crate::make::ctor_value(
        cx,
        *ctor,
        cx.region().run(given),
    )))
}

/// Whether a type that stands under `locals` holds an array at any depth,
/// in a field in the program. `None` where its layout is not known.
///
/// # Cost
///
/// Walks the type once, whole: each field of each constructor of a `type`, each
/// field of a tuple type, evaluating the type of each field with [`eval_at`] and
/// asking its class with [`class_of`]. A `type` met again is compared by
/// conversion with the one it was met at, one conversion for each argument. It
/// stops at the first array. The walk is bounded by [`MAX_DEPTH`], and it keeps
/// no table, so a type that shares a part is walked once for each way to reach
/// it.
///
/// # Called by
///
/// [`filled`], for every part of the value it reads.
pub fn holds_array<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Option<bool>, CoreError> {
    let mut walk = Types {
        outer: locals,
        inner: Vec::new(),
        formers: Vec::new(),
        levels,
    };
    walk.holds(cx, *ty, 0)
}

/// A walk over a type, through the fields in the program.
struct Types<'a, 'r> {
    outer: Locals<'a, 'r>,
    /// The type of each field the walk opened.
    inner: Vec<Option<Value<'r>>>,
    /// The formers whose fields the walk is reading, with their arguments.
    formers: Vec<(TypeConId, Vec<Value<'r>>)>,
    levels: &'a mut LevelGraph,
}

impl<'r> Types<'_, 'r> {
    fn level(&self) -> Lvl {
        let opened = count(self.inner.len());
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn type_of(&self, level: Lvl) -> Option<Value<'r>> {
        match level.0.checked_sub(self.outer.depth()) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned().flatten(),
        }
    }

    fn class(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        class_of(cx, seen, ty)
    }

    /// Whether two arguments of a former are the same.
    fn same(
        &mut self,
        cx: &mut Cx<'r>,
        one: &Value<'r>,
        other: &Value<'r>,
    ) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: self.level(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    fn holds(
        &mut self,
        cx: &mut Cx<'r>,
        ty: Value<'r>,
        rec: u32,
    ) -> Result<Option<bool>, CoreError> {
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
                self.fields(cx, &binders, closure.env, next)
            }
            Value::TypeCon(id, args, levels) => {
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
                let params = cx.store().telescope_len(decl.own_params) as usize;
                let ctors = decl.ctors.clone();
                let Some(given) = args.get(..params) else {
                    return Ok(None);
                };
                let env = crate::eval::former_env(cx, *id, *levels)
                    .extend(cx.region(), given.iter().cloned());
                self.formers.push((*id, args.to_vec()));
                let mut found = Some(false);
                for ctor in &ctors {
                    let fields = cx
                        .signature()
                        .ctor(*ctor)
                        .and_then(|decl| cx.store().telescope(decl.own_fields))
                        .ok_or(CoreError::BadId)?
                        .to_vec();
                    match self.fields(cx, &fields, env, next)? {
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
            Value::Rigid(Head::Global(id, ..), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [] => &[],
                    [Elim::App(args)] => args,
                    _ => return Ok(None),
                };
                match args {
                    [_, _] if builtins.global(library::Known::PreludeArray) == Some(*id) => {
                        Ok(Some(true))
                    }
                    [of] if builtins.global(library::Known::BytesUnaligned) == Some(*id) => {
                        self.holds(cx, *of, next)
                    }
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
        cx: &mut Cx<'r>,
        binders: &[Binder],
        mut env: Env<'r>,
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
                match self.holds(cx, ty, rec)? {
                    Some(false) => {}
                    Some(true) => {
                        found = Some(true);
                        break;
                    }
                    None => found = None,
                }
            }
            env = env.push(cx.region(), Value::var(self.level()));
            self.inner.push(Some(ty));
        }
        self.inner.truncate(before);
        Ok(found)
    }
}

/// The type of the top-level constant `id`: a definition with a body that
/// unfolds, whose type is no function type and is of class `linear` or `free`
/// (`lang.md` 2.15). `None` for any other global.
fn constant_type<'r>(cx: &Cx<'r>, id: GlobalId, rec: u32) -> Result<Option<Value<'r>>, CoreError> {
    let Some(decl) = cx.signature().global(id) else {
        return Ok(None);
    };
    let constant = decl.kind == GlobalKind::Def
        && decl.has_body()
        && decl.unfold == Unfold::Transparent
        && !cx.signature().is_action(id);
    if !constant {
        return Ok(None);
    }
    let ty = eval_at(cx, &Env::empty(), decl.ty, rec)?;
    if matches!(force_at(cx, ty, rec)?, Value::Pi(..)) {
        return Ok(None);
    }
    let class = class_of(cx, crate::class::Locals::Types(&[]), &ty)?;
    Ok(matches!(class, Class4::One | Class4::Many).then_some(ty))
}

/// Whether a value is one the program has in hand (`lang.md` 2.10): a
/// variable held in the program, as `held` says by level, a top-level
/// constant, a call that is given values, or a field in the program of
/// one. A tuple or a constructor of such values is read with its type, by
/// [`in_hand_typed`]. An array in hand is `n` values, so every cell of it is full.
///
/// # Cost
///
/// One [`force_at_with`] of the head. A call of a function adds, for the
/// function, an evaluation of its type and of the type of each binder, a
/// class for each binder, and one [`in_hand`] for each argument that stands for a
/// binder held in the program, so it recurses over the arguments. A projection
/// adds one force of the type, an evaluation of the type of the field, and one
/// projection for each field before it, so a path to field `k` costs `k` projections
/// for each step. It never reads the value apart from its head, its arguments and
/// its projections.
///
/// # Mirrors
///
/// `lus_kernel::cells::in_hand` checks this again: a value the program has in
/// hand (`lang.md` 2.10).
///
/// # Called by
///
/// [`filled`], `crate::valid::Judge::value_runs`.
pub fn in_hand<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    held: &dyn Fn(Lvl) -> bool,
    value: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let (mut base, spine, mut ty) = match force_at_with(cx, *value, rec, Unfolding::No)? {
        Value::Rigid(Head::Var(level), spine) => {
            if !held(level) {
                return Ok(false);
            }
            let Some(ty) = locals.type_of(level) else {
                return Ok(false);
            };
            (Value::Rigid(Head::Var(level), Spine::new()), spine, ty)
        }
        // A global applied is a call of a function, read below by its type
        // (`lang.md` 2.10).
        Value::Rigid(Head::Global(id, levels), spine)
        | Value::Unfold(UnfoldHead::Global(id, levels), spine, _)
            if matches!(spine.first(), Some(Elim::App(_))) =>
        {
            let Some(decl) = cx.signature().global(id) else {
                return Ok(false);
            };
            let ty = eval_at(cx, &Env::empty(), decl.ty, rec)?;
            (crate::eval::global_value(cx, id, levels)?, spine, ty)
        }
        // A type keeps the name of a constant, and the name is a value in
        // hand that is closed (`lang.md` 2.10).
        Value::Rigid(Head::Global(id, levels), spine)
        | Value::Unfold(UnfoldHead::Global(id, levels), spine, _) => {
            let Some(ty) = constant_type(cx, id, rec)? else {
                return Ok(false);
            };
            (crate::eval::global_value(cx, id, levels)?, spine, ty)
        }
        _ => return Ok(false),
    };
    for elim in &spine {
        // A call of a function that runs, given values, gives values,
        // whatever its head: a global, a local function, a function value
        // or a field of a key. Its type says it runs (`lang.md` 2.10).
        let (field, name) = match elim {
            Elim::Proj(field, name) => (field, name),
            Elim::App(args) => {
                let Some(given) = given_values(cx, locals, held, ty, args, rec)? else {
                    return Ok(false);
                };
                base = crate::eval::apply_spine(cx, base, Spine::one(Elim::App(*args)), rec)?;
                ty = given;
                continue;
            }
            _ => return Ok(false),
        };
        let at = *field as usize;
        let (binders, env) = match force_at(cx, ty, rec)? {
            Value::TupleTy(closure, _) => {
                let binders = cx.store().telescope(closure.telescope);
                (binders.ok_or(CoreError::BadId)?.to_vec(), closure.env)
            }
            Value::TypeCon(id, args, levels) => {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let params = cx.store().telescope_len(decl.own_params) as usize;
                let [ctor] = decl.ctors.as_slice() else {
                    return Ok(false);
                };
                let fields = cx
                    .signature()
                    .ctor(*ctor)
                    .and_then(|decl| cx.store().telescope(decl.own_fields))
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let Some(given) = args.get(..params) else {
                    return Ok(false);
                };
                (
                    fields,
                    crate::eval::former_env(cx, id, levels)
                        .extend(cx.region(), given.iter().cloned()),
                )
            }
            _ => return Ok(false),
        };
        let Some(binder) = binders.get(at) else {
            return Ok(false);
        };
        let mut env = env;
        for (number, earlier) in binders.iter().take(at).enumerate() {
            let number = u32::try_from(number).map_err(|_| CoreError::Malformed)?;
            env = env.push(
                cx.region(),
                crate::eval::project(cx, base, number, earlier.name)?,
            );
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

/// Whether `value`, of the type `ty`, is one the program has in hand
/// (`lang.md` 2.10): what [`in_hand`] says, or a tuple or a constructor of
/// that type whose fields in the program are each in hand, a number or a
/// function, each read at the type of its field. The type says which
/// fields are in the program, and that a list is no array: the contents of
/// an array are a list of constructors, and are no value of the program.
///
/// # Cost
///
/// One [`in_hand`], then a force of the value and of the type, and for each
/// field an evaluation and a class of its type and one [`in_hand_typed`] of
/// the field, so it recurses over the parts.
///
/// # Mirrors
///
/// `lus_kernel::cells::in_hand_typed` checks this again: a tuple or a
/// constructor of values in hand (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::filled::Read::value`,
/// `crate::valid::Judge::value_runs`.
pub fn in_hand_typed<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    held: &dyn Fn(Lvl) -> bool,
    value: &Value<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if in_hand(cx, locals, held, value, rec)? {
        return Ok(true);
    }
    let shape = force_at(cx, *ty, rec)?;
    let (binders, env, parts) = match (force_at(cx, *value, rec)?, shape) {
        (Value::Tuple(_, fields), Value::TupleTy(closure, _)) => {
            let binders = cx.store().telescope(closure.telescope);
            let binders = binders.ok_or(CoreError::BadId)?.to_vec();
            (binders, closure.env, fields.to_vec())
        }
        (Value::Ctor(id, args, ..), Value::TypeCon(former, given, levels)) => {
            let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
            if decl.type_con != former {
                return Ok(false);
            }
            let declared = cx.signature().type_con(former).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(declared.own_params) as usize;
            let binders = cx.store().telescope(decl.own_fields);
            let binders = binders.ok_or(CoreError::BadId)?.to_vec();
            let (Some(given), Some(fields)) = (given.get(..params), args.get(params..)) else {
                return Ok(false);
            };
            let env = crate::eval::former_env(cx, former, levels)
                .extend(cx.region(), given.iter().cloned());
            (binders, env, fields.to_vec())
        }
        _ => return Ok(false),
    };
    if binders.len() != parts.len() {
        return Ok(false);
    }
    let mut env = env;
    for (binder, part) in binders.iter().zip(&parts) {
        let part_ty = eval_at(cx, &env, binder.ty, rec)?;
        env = env.push(cx.region(), *part);
        let class = match binder.written {
            Written::Ghost => Class4::Zero,
            Written::Tracked => Class4::Tracked,
            Written::Once | Written::None => class_of(cx, locals, &part_ty)?,
        };
        if matches!(class, Class4::Zero | Class4::Tracked)
            || !matches!(integer_at(cx, &part_ty, rec)?, Integer::Other)
            || matches!(force_at(cx, part_ty, rec)?, Value::Pi(..))
        {
            continue;
        }
        if !in_hand_typed(cx, locals, held, part, &part_ty, rec.saturating_add(1))? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The type of what a call of a function of the type `ty` gives, where the
/// call is a value in hand (`lang.md` 2.10): `ty` is a function type that
/// runs, no `ghost` or `tracked` function, what it gives is held in the
/// program, and each argument for a binder held in the program is in hand
/// or a number. `None` for any other call.
fn given_values<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    held: &dyn Fn(Lvl) -> bool,
    ty: Value<'r>,
    args: &[Value<'r>],
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Pi(closure, PiClass::Computed) = force_at(cx, ty, rec)? else {
        return Ok(None);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if binders.len() != args.len() {
        return Ok(None);
    }
    let mut env = closure.env;
    for (binder, arg) in binders.iter().zip(args) {
        let binder_ty = eval_at(cx, &env, binder.ty, rec)?;
        env = env.push(cx.region(), *arg);
        let class = match binder.written {
            Written::Ghost => Class4::Zero,
            Written::Tracked => Class4::Tracked,
            Written::Once | Written::None => class_of(cx, locals, &binder_ty)?,
        };
        if matches!(class, Class4::Zero | Class4::Tracked) {
            continue;
        }
        let integer = !matches!(
            crate::integer::integer_at(cx, &binder_ty, rec)?,
            crate::integer::Integer::Other
        );
        if !integer && !in_hand(cx, locals, held, arg, rec.saturating_add(1))? {
            return Ok(None);
        }
    }
    if !declared_held(cx, &closure, &binders, rec)? {
        return Ok(None);
    }
    Ok(Some(crate::eval::close_body(cx, &closure, args, rec)?))
}

/// Whether the result of a function type is declared held in the program,
/// at `linear` or `free`, read under its binders and not at the arguments of one
/// call: a result `T` is of a class not known, whatever `T` a call gives
/// (`lang.md` 2.10).
fn declared_held<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    binders: &[Binder],
    rec: u32,
) -> Result<bool, CoreError> {
    // The type is closed, so its binders are opened past every local a
    // branch defined (`lang.md` 2.6).
    let base = cx.past_defs().0;
    let mut env = closure.env;
    let mut types = Vec::with_capacity(binders.len());
    let mut opened = Vec::with_capacity(binders.len());
    for (at, binder) in binders.iter().enumerate() {
        types.push(eval_at(cx, &env, binder.ty, rec)?);
        let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
        let variable = Value::var(Lvl(base.saturating_add(at)));
        env = env.push(cx.region(), variable);
        opened.push(variable);
    }
    let result = crate::eval::close_body(cx, closure, &opened, rec)?;
    let type_of = |level: Lvl| {
        level
            .0
            .checked_sub(base)
            .and_then(|at| types.get(at as usize).cloned())
    };
    let count = u32::try_from(types.len()).map_err(|_| CoreError::Malformed)?;
    let locals = Locals::Lookup(Lvl(base.saturating_add(count)), &type_of);
    Ok(matches!(
        class_of(cx, locals, &result)?,
        Class4::One | Class4::Many
    ))
}

/// Where a reading proved `Filled`, the proof; where it stopped, why.
type Proved<'r> = Result<Value<'r>, Box<Stops<'r>>>;

/// The names of the prelude a proof of `Filled` is written with.
struct Steps {
    filled: GlobalId,
    layout: GlobalId,
    held: GlobalId,
    has_array: GlobalId,
    no_array: GlobalId,
    solid_no_array: GlobalId,
    cons: GlobalId,
    append: GlobalId,
    contents: GlobalId,
    replicate: GlobalId,
    take: GlobalId,
    drop: GlobalId,
    update: GlobalId,
    unit: CtorId,
    no: CtorId,
}

impl Steps {
    fn new<'r>(cx: &Cx<'r>) -> Option<Steps> {
        let builtins = cx.signature().builtins();
        let [
            no_array,
            solid_no_array,
            cons,
            append,
            contents,
            replicate,
            take,
            drop,
            update,
            has_array,
        ] = builtins.globals(library::Known::FILLED_STEPS);
        Some(Steps {
            filled: builtins.global(library::Known::PreludeFilled)?,
            layout: builtins.global(library::Known::PreludeLayoutOf)?,
            held: builtins.global(library::Known::PreludeHeld)?,
            has_array: has_array?,
            no_array: no_array?,
            solid_no_array: solid_no_array?,
            cons: cons?,
            append: append?,
            contents: contents?,
            replicate: replicate?,
            take: take?,
            drop: drop?,
            update: update?,
            unit: builtins.ctor(library::Known::PreludeUnitUnit)?,
            no: builtins.ctor(library::Known::PreludeBoolNo)?,
        })
    }

    /// A new mention of `id` applied to `args` (`lang.md` 1.4).
    fn call<'r>(cx: &Cx<'r>, id: GlobalId, args: Vec<Value<'r>>) -> Value<'r> {
        let levels = crate::make::levels(cx, crate::make::Owner::Global(id));
        Steps::call_at(cx.region(), (id, levels), args)
    }

    /// The mention `id` at `levels` applied to `args`.
    fn call_at<'r>(
        region: &'r Region,
        (id, levels): (GlobalId, crate::value::Levels<'r>),
        args: Vec<Value<'r>>,
    ) -> Value<'r> {
        Value::Rigid(
            Head::Global(id, levels),
            Spine::one(Elim::App(region.run(args))),
        )
    }

    /// `.Unit`, the proof where nothing is asked.
    fn unit<'r>(&self, cx: &Cx<'r>) -> Value<'r> {
        crate::make::ctor_value(cx, self.unit, cx.region().run(Vec::new()))
    }

    /// `has_array(layout(ty))`, which computes where it is forced.
    fn has_array<'r>(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let layout = Steps::call(cx, self.layout, vec![*ty]);
        let has_array = crate::make::global_value(cx, self.has_array)?;
        crate::eval::apply(cx, has_array, cx.region().run([layout]))
    }
}

/// One reading of a value at a type.
struct Read<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    outer: Locals<'a, 'r>,
    held: &'a [bool],
    known: &'a [Known<'r>],
    path: Vec<Name>,
    steps: Steps,
}

impl<'r> Read<'_, 'r> {
    fn same(&mut self, one: &Value<'r>, other: &Value<'r>) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: Lvl(self.outer.depth()),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    fn stops(&self, why: Why<'r>) -> Proved<'r> {
        Err(Box::new(Stops {
            path: self.path.clone(),
            cell: None,
            why,
        }))
    }

    /// The proof a fact in scope gives of this value, when one says it.
    fn assumed(
        &mut self,
        ty: &Value<'r>,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        if let Some(proof) = self.of_valid_bytes(ty, value)? {
            return Ok(Some(proof));
        }
        for fact in self.known {
            match fact {
                Known::Value(of, held, proof) => {
                    if self.same(of, ty)? && self.same(held, value)? {
                        return Ok(Some(*proof));
                    }
                }
                Known::Every(of, proof) => {
                    if self.same(of, ty)? {
                        let args = self.cx.region().run([*value]);
                        return Ok(Some(crate::eval::apply(self.cx, *proof, args)?));
                    }
                }
            }
        }
        Ok(None)
    }

    /// The proof that `from_bytes(valid)` at `ty` is filled: the field
    /// `filled` of `valid`, which says it of the value it holds (`lang.md`
    /// 3.5). The value is read as it is written, a call of `from_bytes`.
    fn of_valid_bytes(
        &mut self,
        ty: &Value<'r>,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let (Some(from_bytes), Some(valid)) = (
            builtins.global(library::Known::BytesFromBytes),
            builtins.ctor(library::Known::BytesValidValid),
        ) else {
            return Ok(None);
        };
        let (id, spine) = match force_at_with(self.cx, *value, 0, Unfolding::No)? {
            Value::Rigid(Head::Global(id, ..), spine)
            | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => (id, spine),
            _ => return Ok(None),
        };
        if id != from_bytes {
            return Ok(None);
        }
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        let [of, _, proof] = &args[..] else {
            return Ok(None);
        };
        if !self.same(of, ty)? {
            return Ok(None);
        }
        let Some(fields) = self
            .cx
            .signature()
            .ctor(valid)
            .and_then(|decl| self.cx.store().telescope(decl.own_fields))
            .map(<[Binder]>::to_vec)
        else {
            return Ok(None);
        };
        // The field whose type is a `Filled`: `filled: Filled(value)`.
        let Some(filled) = self
            .cx
            .signature()
            .builtins()
            .global(library::Known::PreludeFilled)
        else {
            return Ok(None);
        };
        let store = self.cx.store();
        let is_filled = |term: lus_term::ids::TermId| match store.term(term) {
            Some(lus_term::term::Term::App(head, _)) => {
                matches!(store.term(head), Some(lus_term::term::Term::Global(id, _)) if id == filled)
            }
            _ => false,
        };
        let Some((number, field)) = fields
            .iter()
            .enumerate()
            .find(|(_, field)| is_filled(field.ty))
        else {
            return Ok(None);
        };
        let number = u32::try_from(number).unwrap_or(u32::MAX);
        Ok(Some(crate::eval::project(
            self.cx, *proof, number, field.name,
        )?))
    }

    /// The proof a fact in scope gives of an array that is this list of
    /// cells of `elem`. It is stated at an array of `elem`: at another type
    /// it says nothing of these cells.
    fn assumed_cells(
        &mut self,
        elem: &Value<'r>,
        list: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let array = self
            .cx
            .signature()
            .builtins()
            .global(library::Known::PreludeArray);
        for fact in self.known {
            let Known::Value(of, held, proof) = fact else {
                continue;
            };
            let of = match force_at(self.cx, *of, 0)? {
                Value::Array(parts) => parts.0,
                Value::Rigid(Head::Global(id, ..), spine) if array == Some(id) => {
                    match spine.as_slice() {
                        [Elim::App(args)] => match &args[..] {
                            [of, _] => *of,
                            _ => continue,
                        },
                        _ => continue,
                    }
                }
                _ => continue,
            };
            if self.same(held, list)? && self.same(&of, elem)? {
                return Ok(Some(*proof));
            }
        }
        Ok(None)
    }

    /// The proof that every value of `ty` is filled because its layout holds
    /// no array: `.Reflexivity` of `has_array(layout(ty))`, which the checker
    /// computes here as the kernel will. `None` where it does not compute
    /// to `.No`.
    fn no_array(&mut self, ty: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let has_array = self.steps.has_array(self.cx, ty)?;
        let answer = force_at(self.cx, has_array, 0)?;
        if !matches!(&answer, Value::Ctor(id, args, ..) if *id == self.steps.no && args.is_empty())
        {
            return Ok(None);
        }
        let Some(bool_type) = self
            .cx
            .signature()
            .ctor(self.steps.no)
            .map(|decl| decl.type_con)
        else {
            return Err(CoreError::BadId);
        };
        let Some(eq) = self
            .cx
            .signature()
            .builtins()
            .type_con(library::Known::PreludeEqual)
        else {
            return Ok(None);
        };
        let goal = crate::make::type_con_value(
            self.cx,
            eq,
            self.cx.region().run(vec![
                crate::make::type_con_value(self.cx, bool_type, self.cx.region().run(Vec::new())),
                has_array,
                answer,
            ]),
        );
        crate::eval::refl_of(self.cx, &goal, 0)
    }

    /// The proof of `Filled(ty, value)` where the type holds no array.
    fn every(&mut self, ty: &Value<'r>, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        Ok(self
            .no_array(ty)?
            .map(|none| Steps::call(self.cx, self.steps.no_array, vec![*ty, *value, none])))
    }

    fn class(&self, ty: &Value<'r>) -> Result<Class4, CoreError> {
        class_of(self.cx, self.outer, ty)
    }

    /// The proof of `Filled(ty, value)`, or where the reading stops.
    fn value(
        &mut self,
        ty: &Value<'r>,
        value: &Value<'r>,
        rec: u32,
    ) -> Result<Proved<'r>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let holds = holds_array(self.cx, self.levels, self.outer, ty)?;
        if holds == Some(false)
            && let Some(proof) = self.every(ty, value)?
        {
            return Ok(Ok(proof));
        }
        if let Some(proof) = self.assumed(ty, value)? {
            return Ok(Ok(proof));
        }
        // A value in hand is filled whatever the layout of its type, which
        // the proof `held` does not read (`lang.md` 2.10, 3.1).
        let in_hand = in_hand_typed(
            self.cx,
            self.outer,
            &|level: Lvl| self.held.get(level.0 as usize) == Some(&true),
            value,
            ty,
            rec,
        )?;
        if in_hand {
            let held = Steps::call(self.cx, self.steps.held, vec![*ty, *value]);
            return Ok(Ok(held));
        }
        if holds.is_none() {
            return Ok(self.stops(Why::Layout(*ty)));
        }
        let builtins = *self.cx.signature().builtins();
        // An element of a list at an index that is not known: every value
        // of the list is filled, as `contents` of it reads them.
        let made = force_at_with(self.cx, *value, rec, Unfolding::No)?;
        if let (Some(nth), Some(filled_nth)) = (
            builtins.global(library::Known::PreludeNth),
            builtins.global(library::Known::PreludeElementOfFilledContentsIsFilled),
        ) && let Some((head, [_, items, index, in_bounds])) = made.call()
            && head == nth
        {
            let (items, index, in_bounds) = (*items, *index, *in_bounds);
            return Ok(match self.items(ty, items, next)? {
                Ok(all) => Ok(Steps::call(
                    self.cx,
                    filled_nth,
                    vec![*ty, items, index, in_bounds, all],
                )),
                Err(stops) => Err(stops),
            });
        }
        let forced = force_at(self.cx, *ty, rec)?;
        // A type that holds no array but whose layout does not compute has
        // no proof but by its fields.
        let unwritten = |read: &Self| match holds {
            Some(false) => Ok(read.stops(Why::Layout(*ty))),
            _ => Ok(read.stops(Why::NotWritten(*value, *ty))),
        };
        match &forced {
            Value::Array(parts) => {
                let elem = parts.0;
                self.cells(&elem, *value, Some(ty), &mut 0, next)
            }
            Value::Rigid(Head::Global(id, ..), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [Elim::App(args)] => args,
                    _ => return unwritten(self),
                };
                match args {
                    [elem, _] if builtins.global(library::Known::PreludeArray) == Some(*id) => {
                        self.cells(&elem.clone(), *value, Some(ty), &mut 0, next)
                    }
                    // `Filled` of `pack(item)` is `Filled` of `item`.
                    [of] if builtins.global(library::Known::BytesUnaligned) == Some(*id) => {
                        let made = force_at_with(self.cx, *value, rec, Unfolding::No)?;
                        match made.call() {
                            Some((pack, [_, item]))
                                if builtins.global(library::Known::BytesPack) == Some(pack) =>
                            {
                                self.value(&of.clone(), &item.clone(), next)
                            }
                            _ => unwritten(self),
                        }
                    }
                    _ => unwritten(self),
                }
            }
            Value::TupleTy(..) | Value::TypeCon(..)
                if crate::layout::closed_laid(self.cx, &forced)?.is_none() =>
            {
                Ok(self.stops(Why::Layout(*ty)))
            }
            Value::TupleTy(closure, _) => {
                let Value::Tuple(_, values) = force_at(self.cx, *value, rec)? else {
                    return unwritten(self);
                };
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                if binders.len() != values.len() {
                    return unwritten(self);
                }
                self.fields(&binders, closure.env, &values, next)
            }
            Value::TypeCon(id, args, levels) => {
                let Value::Ctor(ctor, values, ..) = force_at(self.cx, *value, rec)? else {
                    return unwritten(self);
                };
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
                let fields = self
                    .cx
                    .signature()
                    .ctor(ctor)
                    .and_then(|decl| self.cx.store().telescope(decl.own_fields))
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let (Some(given), Some(values)) = (args.get(..params), values.get(params..)) else {
                    return unwritten(self);
                };
                if values.len() != fields.len() {
                    return unwritten(self);
                }
                let env = crate::eval::former_env(self.cx, *id, *levels)
                    .extend(self.cx.region(), given.iter().cloned());
                self.fields(&fields, env, values, next)
            }
            _ => unwritten(self),
        }
    }

    /// The fields of a value written out, each field in the program at its
    /// type. The proof is the chain of their proofs, as the layout of a
    /// record chains its fields in the program (`lang.md` 2.10).
    fn fields(
        &mut self,
        binders: &[Binder],
        mut env: Env<'r>,
        values: &[Value<'r>],
        rec: u32,
    ) -> Result<Proved<'r>, CoreError> {
        let mut proved = Vec::new();
        for (binder, value) in binders.iter().zip(values) {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            env = env.push(self.cx.region(), *value);
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(&ty)?,
            };
            if matches!(class, Class4::Zero | Class4::Tracked) {
                continue;
            }
            self.path.push(binder.name);
            let read = self.value(&ty, value, rec)?;
            self.path.pop();
            match read {
                Ok(proof) => proved.push((binder.name, ty, *value, proof)),
                Err(stops) => return Ok(Err(stops)),
            }
        }
        self.chain(proved).map(Ok)
    }

    /// The tuple of the proofs of the fields, `(head, tail)` to `.Unit`. Each
    /// link is written with its type, the tuple type of `Filled` of each
    /// field from it on.
    fn chain(
        &mut self,
        proved: Vec<(Name, Value<'r>, Value<'r>, Value<'r>)>,
    ) -> Result<Value<'r>, CoreError> {
        let depth = self.outer.depth();
        let identity = (0..depth).fold(Env::empty(), |env, at| {
            env.push(self.cx.region(), Value::var(Lvl(at)))
        });
        let Some(unit_type) = self
            .cx
            .signature()
            .ctor(self.steps.unit)
            .map(|decl| decl.type_con)
        else {
            return Err(CoreError::BadId);
        };
        let mut proof = self.steps.unit(self.cx);
        let mut tail_type =
            crate::make::type_con_value(self.cx, unit_type, self.cx.region().run(Vec::new()));
        for (name, ty, value, here) in proved.into_iter().rev() {
            let said = Steps::call(self.cx, self.steps.filled, vec![ty, value]);
            let head = quote(self.cx, Lvl(depth), &said, QuoteMode::Folded)?;
            let tail = quote(self.cx, Lvl(depth + 1), &tail_type, QuoteMode::Folded)?;
            let binders = [
                Binder::new(name, head, Written::None, false),
                Binder::new(name, tail, Written::None, false),
            ];
            let telescope = self.cx.store_mut().add_telescope(&binders);
            let term = self.cx.store_mut().add(
                lus_term::term::Term::TupleTy(telescope, None),
                Origin::CHECKER,
            );
            let link = Value::TupleTy(
                Closure {
                    env: identity,
                    telescope,
                    body: term,
                },
                None,
            );
            proof = Value::Tuple(
                Lazy::ready(self.cx.region(), link),
                self.cx.region().run(vec![here, proof]),
            );
            tail_type = link;
        }
        Ok(proof)
    }

    /// The cells of an array, a list of contents of `elem`: the proof of
    /// `FilledCells(elem, list)`, which `Filled` of the array computes to.
    /// `array` is the type of the array the list is, while the steps read
    /// keep its length. `at` is the place of the next cell, as far as it is
    /// known.
    fn cells(
        &mut self,
        elem: &Value<'r>,
        list: Value<'r>,
        array: Option<&Value<'r>>,
        at: &mut u64,
        rec: u32,
    ) -> Result<Proved<'r>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        // What wraps the proof of the cells read last: the steps are read
        // from the front of the list, and their lemmas take the proof of
        // what follows.
        let region = self.cx.region();
        let mut wraps: Vec<Box<dyn FnOnce(Value<'r>) -> Value<'r> + 'r>> = Vec::new();
        let finish = |wraps: Vec<Box<dyn FnOnce(Value<'r>) -> Value<'r> + 'r>>,
                      proof: Value<'r>| {
            wraps
                .into_iter()
                .rev()
                .fold(proof, |proof, wrap| wrap(proof))
        };
        let mut list = list;
        let mut array = array.cloned();
        let mut steps = 0usize;
        loop {
            steps = steps.saturating_add(1);
            if steps > MAX_CELLS {
                return Ok(self.stops(Why::Cells(list)));
            }
            let folded = force_at_with(self.cx, list, 0, Unfolding::No)?;
            if let Some((id, args)) = folded.call() {
                let id = Some(id);
                match args {
                    // Every cell is full, of a value of the list.
                    [_, items] if id == builtins.global(library::Known::PreludeContents) => {
                        let proof = match self.items(elem, *items, next)? {
                            Ok(proof) => proof,
                            Err(stops) => return Ok(Err(stops)),
                        };
                        return Ok(Ok(finish(wraps, proof)));
                    }
                    [_, left, right] if id == builtins.global(library::Known::PreludeAppend) => {
                        let first = match self.cells(elem, *left, None, at, next)? {
                            Ok(proof) => proof,
                            Err(stops) => return Ok(Err(stops)),
                        };
                        let (lemma, elem, left, right) = (self.steps.append, *elem, *left, *right);
                        list = right;
                        array = None;
                        let mention = (
                            lemma,
                            crate::make::levels(self.cx, crate::make::Owner::Global(lemma)),
                        );
                        wraps.push(Box::new(move |second| {
                            Steps::call_at(region, mention, vec![elem, left, right, first, second])
                        }));
                        continue;
                    }
                    [_, times, item] if id == builtins.global(library::Known::PreludeReplicate) => {
                        let none = matches!(
                            force_at(self.cx, *times, 0)?,
                            Value::Nat(number) if *number == BigUint::from(0u8)
                        );
                        if none {
                            return Ok(Ok(finish(wraps, self.steps.unit(self.cx))));
                        }
                        let (value, here) = match self.content(elem, &item.clone(), *at, next)? {
                            Ok(read) => read,
                            Err(stops) => return Ok(Err(stops)),
                        };
                        let proof = Steps::call(
                            self.cx,
                            self.steps.replicate,
                            vec![*elem, *times, value, here],
                        );
                        return Ok(Ok(finish(wraps, proof)));
                    }
                    [_, count, cells]
                        if id == builtins.global(library::Known::PreludeTake)
                            || id == builtins.global(library::Known::PreludeDrop) =>
                    {
                        let lemma = match id == builtins.global(library::Known::PreludeTake) {
                            true => self.steps.take,
                            false => self.steps.drop,
                        };
                        let (elem, count, inner) = (*elem, *count, *cells);
                        list = *cells;
                        array = None;
                        let mention = (
                            lemma,
                            crate::make::levels(self.cx, crate::make::Owner::Global(lemma)),
                        );
                        wraps.push(Box::new(move |all| {
                            Steps::call_at(region, mention, vec![elem, count, inner, all])
                        }));
                        continue;
                    }
                    [_, cells, index, cell]
                        if id == builtins.global(library::Known::PreludeUpdate) =>
                    {
                        let (value, here) = match self.content(elem, &cell.clone(), *at, next)? {
                            Ok(read) => read,
                            Err(stops) => return Ok(Err(stops)),
                        };
                        let (lemma, elem, inner, index) =
                            (self.steps.update, *elem, *cells, *index);
                        list = *cells;
                        let mention = (
                            lemma,
                            crate::make::levels(self.cx, crate::make::Owner::Global(lemma)),
                        );
                        wraps.push(Box::new(move |all| {
                            Steps::call_at(
                                region,
                                mention,
                                vec![elem, inner, index, value, all, here],
                            )
                        }));
                        continue;
                    }
                    _ => {}
                }
            }
            // A fact in scope says it of these cells.
            if let Some(proof) = self.assumed_cells(elem, &folded)? {
                return Ok(Ok(finish(wraps, proof)));
            }
            // An array in hand under the cells written since, as a field of
            // a record in its cell is: every cell of it is full
            // (`lang.md` 2.10).
            if let Some(array) = &array
                && in_hand_typed(
                    self.cx,
                    self.outer,
                    &|level: Lvl| self.held.get(level.0 as usize) == Some(&true),
                    &folded,
                    array,
                    rec,
                )?
            {
                let held = Steps::call(self.cx, self.steps.held, vec![*array, folded]);
                return Ok(Ok(finish(wraps, held)));
            }
            if let Value::Unfold(_, _, work) = &folded {
                list = work.get(self.cx, 0)?;
                continue;
            }
            match force_at(self.cx, folded, 0)? {
                Value::Ctor(id, args, ..)
                    if builtins.ctor(library::Known::PreludeListNil) == Some(id)
                        && args.len() <= 1 =>
                {
                    return Ok(Ok(finish(wraps, self.steps.unit(self.cx))));
                }
                Value::Ctor(id, args, ..)
                    if builtins.ctor(library::Known::PreludeListPrepend) == Some(id) =>
                {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let (value, here) = match self.content(elem, head, *at, next)? {
                        Ok(read) => read,
                        Err(stops) => return Ok(Err(stops)),
                    };
                    *at = at.saturating_add(1);
                    let (lemma, elem, rest) = (self.steps.cons, *elem, *tail);
                    list = *tail;
                    array = None;
                    let mention = (
                        lemma,
                        crate::make::levels(self.cx, crate::make::Owner::Global(lemma)),
                    );
                    wraps.push(Box::new(move |others| {
                        Steps::call_at(region, mention, vec![elem, value, rest, here, others])
                    }));
                }
                _ => return Ok(self.stops(Why::Cells(folded))),
            }
        }
    }

    /// One cell: `.Initialized(x)` with `x` filled. The value and its proof.
    fn content(
        &mut self,
        elem: &Value<'r>,
        content: &Value<'r>,
        at: u64,
        rec: u32,
    ) -> Result<Result<(Value<'r>, Value<'r>), Box<Stops<'r>>>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, *content, 0)? {
            Value::Ctor(id, ..)
                if builtins.ctor(library::Known::PreludeContentUninitialized) == Some(id) =>
            {
                Ok(Err(Box::new(Stops {
                    path: self.path.clone(),
                    cell: Some(at),
                    why: Why::Uninit,
                })))
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(library::Known::PreludeContentInitialized) == Some(id) =>
            {
                match args.last() {
                    Some(item) => Ok(self.value(elem, item, rec)?.map(|proof| (*item, proof))),
                    None => Ok(Err(Box::new(Stops {
                        path: self.path.clone(),
                        cell: Some(at),
                        why: Why::Cells(*content),
                    }))),
                }
            }
            _ => Ok(Err(Box::new(Stops {
                path: self.path.clone(),
                cell: Some(at),
                why: Why::Cells(*content),
            }))),
        }
    }

    /// The cells of an array full of a list of values of `elem`: each value
    /// is filled. Where `elem` holds no array every value is, and so where a
    /// fact says it of every value of `elem`.
    fn items(
        &mut self,
        elem: &Value<'r>,
        items: Value<'r>,
        rec: u32,
    ) -> Result<Proved<'r>, CoreError> {
        let contents = self.steps.contents;
        if holds_array(self.cx, self.levels, self.outer, elem)? == Some(false)
            && let Some(none) = self.no_array(elem)?
        {
            let every = Steps::call(self.cx, self.steps.solid_no_array, vec![*elem, none]);
            return Ok(Ok(Steps::call(
                self.cx,
                contents,
                vec![*elem, items, every],
            )));
        }
        // A fact says it of every value of the type, written out or not.
        for fact in self.known {
            if let Known::Every(of, proof) = fact
                && self.same(of, elem)?
            {
                let every = *proof;
                return Ok(Ok(Steps::call(
                    self.cx,
                    contents,
                    vec![*elem, items, every],
                )));
            }
        }
        let builtins = *self.cx.signature().builtins();
        let mut read = Vec::new();
        let mut items = items;
        let mut steps = 0usize;
        loop {
            steps = steps.saturating_add(1);
            if steps > MAX_CELLS {
                return Ok(self.stops(Why::NotWritten(items, *elem)));
            }
            match force_at(self.cx, items, 0)? {
                Value::Ctor(id, args, ..)
                    if builtins.ctor(library::Known::PreludeListNil) == Some(id)
                        && args.len() <= 1 =>
                {
                    break;
                }
                Value::Ctor(id, args, ..)
                    if builtins.ctor(library::Known::PreludeListPrepend) == Some(id) =>
                {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let here = match self.value(elem, head, rec)? {
                        Ok(proof) => proof,
                        Err(stops) => return Ok(Err(stops)),
                    };
                    read.push((*head, *tail, here));
                    items = *tail;
                }
                _ => return Ok(self.stops(Why::NotWritten(items, *elem))),
            }
        }
        // `contents` of a list written out is the cells written out.
        let mut proof = self.steps.unit(self.cx);
        for (head, tail, here) in read.into_iter().rev() {
            let rest = Steps::call(self.cx, contents_of(self.cx)?, vec![*elem, tail]);
            proof = Steps::call(
                self.cx,
                self.steps.cons,
                vec![*elem, head, rest, here, proof],
            );
        }
        Ok(Ok(proof))
    }
}

/// `contents` of the prelude.
fn contents_of<'r>(cx: &Cx<'r>) -> Result<GlobalId, CoreError> {
    cx.signature()
        .builtins()
        .global(library::Known::PreludeContents)
        .ok_or(CoreError::BadId)
}
