//! The forms of memory the language has built in (`lang.md` 0, 2.10, 2.11):
//! a `Part` literal, the cell of a local with its frame mark and its end,
//! the address of a field, the cut of an access to a record by field and
//! its mend, with the shell, and the three readings of a string literal.
//! `Splits`, the judgment on a type that a split by part asks, is here too
//! (3.7).
//!
//! An address is a value and the right to use it is a token, so each rule
//! here is a rule of typing: what a form takes and what it gives. The count
//! of uses says that a token given is used once.
//!
//! What a cut gives is a tuple, and the cell of a field whose type mentions
//! other fields has a tuple type, that no term of the store writes. The
//! kernel adds no term, so it holds the binders of such a type in the value
//! (`value::Made`). A cut and the address of a field are typed from their
//! parts, wherever they stand, and checked piece by piece where their place
//! states the type. The cell of a local is typed where it is bound and
//! nowhere else: only there does its frame mark have an end.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::ids::{Class, GlobalId, Ix, Lvl, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, CELL_FRAME, Form, Range, SortClass, Term, Written};
use num_bigint::BigUint;

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{self, binder_type, binders, enter, eval, fresh, leave, whnf};
use crate::typing::{self, Closedness, Context, Local, Position, check, type_of};
use crate::value::{Elim, Env, FIRST_PLACEHOLDER, Made, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, ending, size};

// ---- the names the forms are read against ------------------------------------

/// The declarations of the library a form speaks of, each known by its name
/// (`lang.md` 2.10, 2.11). A form in a program that lacks one cannot be.
fn named(kernel: &Kernel, id: Option<GlobalId>, at: Origin) -> Result<GlobalId, Refusal> {
    id.ok_or_else(|| kernel.refuse(at, Why::Malformed))
}

/// A declared former applied to every argument.
fn applied_to(id: GlobalId, args: Vec<Value>) -> Value {
    Value::new(ValueKind::Global(id, vec![Elim::App(args)]))
}

/// The arguments of `ty` when it computes to the former `id` applied to
/// `count` of them.
fn arguments(
    kernel: &mut Kernel,
    ty: &Value,
    id: Option<GlobalId>,
    count: usize,
) -> Result<Option<Vec<Value>>, Refusal> {
    let Some(id) = id else {
        return Ok(None);
    };
    let normal = whnf(kernel, ty)?;
    Ok(match normal.kind() {
        ValueKind::Global(head, spine) if *head == id => match spine.as_slice() {
            [Elim::App(args)] if args.len() == count => Some(args.clone()),
            _ => None,
        },
        _ => None,
    })
}

/// The part 1, the whole.
fn whole() -> Value {
    let one = BigUint::from(1u32);
    Value::new(ValueKind::Part(one.clone(), one))
}

/// True when `part` is the whole, by conversion.
fn is_whole(kernel: &mut Kernel, depth: Lvl, part: &Value) -> Result<bool, Refusal> {
    conv(kernel, depth, part, &whole())
}

/// `Ref(ty)`.
fn ref_to(kernel: &Kernel, ty: Value, at: Origin) -> Result<Value, Refusal> {
    let id = named(kernel, kernel.signature.builtins().ref_type, at)?;
    Ok(applied_to(id, vec![ty]))
}

/// `Access(ty, at, content, part)`.
fn access_to(kernel: &Kernel, parts: [Value; 4], at: Origin) -> Result<Value, Refusal> {
    let id = named(kernel, kernel.signature.builtins().access, at)?;
    Ok(applied_to(id, parts.to_vec()))
}

/// `.Uninit`, the content of an empty cell of `ty`.
fn uninit(kernel: &Kernel, ty: &Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().uninit {
        Some(ctor) => Ok(Value::new(ValueKind::Ctor(ctor, vec![ty.clone()]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// `.Init(value)`, the content of a full cell of `ty`.
fn init(kernel: &Kernel, ty: &Value, value: Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().init {
        Some(ctor) => Ok(Value::new(ValueKind::Ctor(ctor, vec![ty.clone(), value]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// What a content is, once it computes to a constructor of `Content`.
enum Held {
    /// `.Uninit`: the cell is empty.
    Empty,
    /// `.Init(v)`: the cell holds `v`.
    Full(Value),
}

/// Reads a content: `.Uninit`, `.Init(v)`, or `None` when it is stuck on
/// something else.
fn held(kernel: &mut Kernel, content: &Value) -> Result<Option<Held>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let normal = whnf(kernel, content)?;
    Ok(match normal.kind() {
        ValueKind::Ctor(id, _) if Some(*id) == builtins.uninit => Some(Held::Empty),
        ValueKind::Ctor(id, args) if Some(*id) == builtins.init => match args.as_slice() {
            [_, value] => Some(Held::Full(value.clone())),
            _ => None,
        },
        _ => None,
    })
}

// ---- a part literal -------------------------------------------------------------

/// The value of the literal `numerator/denominator` in lowest terms, or
/// `None` when either number is zero (`lang.md` 2.11).
pub(crate) fn part_value(numerator: &BigUint, denominator: &BigUint) -> Option<Value> {
    if *numerator == BigUint::ZERO || *denominator == BigUint::ZERO {
        return None;
    }
    let mut factor = numerator.clone();
    let mut rest = denominator.clone();
    while rest != BigUint::ZERO {
        let next = &factor % &rest;
        factor = rest;
        rest = next;
    }
    Some(Value::new(ValueKind::Part(
        numerator / &factor,
        denominator / &factor,
    )))
}

// ---- a record in a cell ---------------------------------------------------------

/// What stands for a field or for a parameter left out in the type of
/// another field.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Slot {
    /// A parameter left out of a some-type, by its number.
    Out(usize),
    /// A field, by its number.
    Field(usize),
}

/// True when the binders of a tuple type are those of a some-type.
pub(crate) fn is_some_type(kernel: &Kernel, telescope: &Telescope) -> Result<bool, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    Ok(some_type(kernel, telescope, &list).is_some())
}

/// The type of a cell read as a record (`lang.md` 2.10): its fields, each a
/// variable of a context that extends the one the type stands in, so that
/// the type of a field is read with the fields before it as unknowns.
///
/// A some-type is the tuple type of its parameters left out, each erased,
/// and of the value (2.3). The cut of a cell of one goes through to the
/// fields of the value, and the parameters left out are variables as the
/// fields are.
struct Record {
    /// The context with the parameters left out and then the fields in
    /// scope.
    inner: Context,
    /// The variable of each parameter left out, and its type.
    outs: Vec<(Value, Value)>,
    /// The binder of each field.
    fields: Vec<Binder>,
    /// The variable of each field, and its type.
    vars: Vec<(Value, Value)>,
    /// The class each field is held at in a value in the program
    /// (`lang.md` 2.4).
    classes: Vec<Class>,
    /// What the type of each field mentions, in order, directly or through
    /// one it mentions.
    mentions: Vec<Vec<Slot>>,
}

impl Record {
    fn depth(&self) -> Lvl {
        self.inner.depth()
    }

    fn slot(&self, slot: Slot) -> Option<&(Value, Value)> {
        match slot {
            Slot::Out(number) => self.outs.get(number),
            Slot::Field(number) => self.vars.get(number),
        }
    }
}

/// The level of a variable with nothing waiting on it.
fn level_of(var: &Value) -> Option<Lvl> {
    match var.kind() {
        ValueKind::Var(lvl, spine) if spine.is_empty() => Some(*lvl),
        _ => None,
    }
}

/// The fields of a type in weak head normal form that has fields: a tuple
/// type, or a `type` with one constructor that refines no index (`lang.md`
/// 2.10).
fn telescope_of(kernel: &Kernel, ty: &Value) -> Option<Telescope> {
    match ty.kind() {
        ValueKind::TupleTy(telescope, _) => Some(telescope.clone()),
        ValueKind::TypeCon(id, args) => {
            let fields = one_constructor(kernel, *id, args.len())?;
            Some(Telescope::of_term(Env::new().extend(args), fields))
        }
        _ => None,
    }
}

/// The fields of the one constructor of a `type` given `given` arguments,
/// when it has exactly one and that one refines no index.
fn one_constructor(
    kernel: &Kernel,
    id: TypeConId,
    given: usize,
) -> Option<lus_core::ids::TelescopeId> {
    let decl = kernel.signature.type_con(id)?;
    let [only] = decl.ctors.as_slice() else {
        return None;
    };
    let ctor = kernel.signature.ctor(*only)?;
    let params = kernel.store.telescope_len(decl.params) as usize;
    (ctor.result_indices.is_empty() && given == params).then_some(ctor.fields)
}

/// The value and the parameters left out of a some-type, given its fields: a
/// tuple type whose last field is named `self` and whose other fields are
/// erased (`lang.md` 2.3, 2.13). No field of the source has that name, so a
/// tuple written with erased fields and then one more is no some-type.
///
/// A some-type that typing computed says that it is one: no name of its
/// binders is one a source wrote.
fn some_type<'b>(
    kernel: &Kernel,
    telescope: &Telescope,
    fields: &'b [Binder],
) -> Option<(&'b Binder, &'b [Binder])> {
    let (last, left_out) = fields.split_last()?;
    let erased = left_out
        .iter()
        .all(|binder| binder.written == Written::Ghost);
    let named = match &telescope.made {
        Some(made) => made.some,
        None => (kernel.some_value)(last.name),
    };
    (named && erased).then_some((last, left_out))
}

/// Reads the type of a cell as a record, or `None` when it has no fields.
fn record_of(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Option<Record>, Refusal> {
    let normal = whnf(kernel, ty)?;
    let mut inner = cx.clone();
    let mut outs = Vec::new();
    let mut telescope = match telescope_of(kernel, &normal) {
        Some(telescope) => telescope,
        None => return Ok(None),
    };
    // The cut of a cell of a some-type goes through to the fields of its
    // value. Any other tuple type is a record, cut field by field.
    if let ValueKind::TupleTy(some, _) = normal.kind() {
        let list = binders(kernel, some, Origin::CHECKER)?;
        if let Some((last, left_out)) = some_type(kernel, some, &list) {
            let mut opened = cx.clone();
            let mut vars = Vec::with_capacity(left_out.len());
            let mut types = Vec::with_capacity(left_out.len());
            for binder in left_out {
                let ty = binder_type(kernel, some, binder, &vars)?;
                vars.push(Value::var(opened.depth()));
                types.push(ty.clone());
                opened = opened.push(Local {
                    ty,
                    definition: None,
                });
            }
            let value_ty = binder_type(kernel, some, last, &vars)?;
            let value_ty = whnf(kernel, &value_ty)?;
            // A value with no fields is no record: its cell is one cell.
            let Some(through) = telescope_of(kernel, &value_ty) else {
                return Ok(None);
            };
            telescope = through;
            inner = opened;
            outs = vars.into_iter().zip(types).collect();
        }
    }
    let fields = binders(kernel, &telescope, Origin::CHECKER)?;
    let mut vars: Vec<(Value, Value)> = Vec::with_capacity(fields.len());
    let mut classes = Vec::with_capacity(fields.len());
    for binder in &fields {
        let earlier: Vec<Value> = vars.iter().map(|(var, _)| var.clone()).collect();
        let ty = binder_type(kernel, &telescope, binder, &earlier)?;
        classes.push(class::field_held(
            kernel,
            &inner,
            Class::One,
            binder.written,
            &ty,
        )?);
        vars.push((Value::var(inner.depth()), ty.clone()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    let mut record = Record {
        inner,
        outs,
        fields,
        vars,
        classes,
        mentions: Vec::new(),
    };
    record.mentions = mentions(kernel, cx, &record)?;
    Ok(Some(record))
}

/// What the type of each field mentions: a field or a parameter left out
/// that occurs in it after evaluation with definitions kept folded, directly
/// or through one it mentions (`lang.md` 2.10).
fn mentions(kernel: &mut Kernel, cx: &Context, record: &Record) -> Result<Vec<Vec<Slot>>, Refusal> {
    let from = cx.depth();
    let upto = record.depth();
    let slot_at = |lvl: Lvl| {
        let number = lvl.0.checked_sub(from.0)? as usize;
        Some(if number < record.outs.len() {
            Slot::Out(number)
        } else {
            Slot::Field(number - record.outs.len())
        })
    };
    let direct = |kernel: &mut Kernel, ty: &Value| -> Result<BTreeSet<Slot>, Refusal> {
        let mut found = BTreeSet::new();
        occurring(kernel, ty, (from, upto), upto, &mut found)?;
        Ok(found.into_iter().filter_map(slot_at).collect())
    };
    // A parameter left out, and a field, mention only what stands before
    // them, so one pass in order closes the relation.
    let mut closed: BTreeMap<Slot, BTreeSet<Slot>> = BTreeMap::new();
    let slots = (0..record.outs.len())
        .map(Slot::Out)
        .chain((0..record.vars.len()).map(Slot::Field));
    for slot in slots {
        let Some((_, ty)) = record.slot(slot) else {
            continue;
        };
        let ty = ty.clone();
        let mut all = direct(kernel, &ty)?;
        for mentioned in all.clone() {
            if let Some(through) = closed.get(&mentioned) {
                all.extend(through.iter().copied());
            }
        }
        closed.insert(slot, all);
    }
    Ok((0..record.vars.len())
        .map(|number| {
            closed
                .get(&Slot::Field(number))
                .map(|all| all.iter().copied().collect())
                .unwrap_or_default()
        })
        .collect())
}

/// Adds to `found` every variable from `range.0` up to `range.1` that
/// occurs in `value`. A function type, a function and a tuple type are
/// opened under variables from `depth` on, so a variable their environment
/// holds and their terms never read is not counted. What a stuck `match` or
/// a local function holds is read by its environment.
pub(crate) fn occurring(
    kernel: &mut Kernel,
    value: &Value,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<(), Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let done = occurring_in(kernel, value, range, depth, found);
    leave(kernel);
    done
}

fn occurring_in(
    kernel: &mut Kernel,
    value: &Value,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<(), Refusal> {
    let mut spine_of: &[Elim] = &[];
    match value.kind() {
        ValueKind::Var(lvl, spine) => {
            if range.0 <= *lvl && *lvl < range.1 {
                found.insert(*lvl);
            }
            spine_of = spine;
        }
        ValueKind::Global(_, spine) | ValueKind::Decided(_, spine) => spine_of = spine,
        ValueKind::Sort(..)
        | ValueKind::Nat(_)
        | ValueKind::U64(_)
        | ValueKind::Integer(..)
        | ValueKind::Str(_)
        | ValueKind::Part(..)
        | ValueKind::Bytes(_)
        | ValueKind::FrozenStr(_)
        | ValueKind::ConstantAt(_)
        | ValueKind::FrozenConstant(_) => {}
        ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
            let vars = occurring_telescope(kernel, telescope, range, depth, found)?;
            let under = Lvl(depth.0.saturating_add(count(vars.len())));
            let body = eval::open(kernel, closure, &vars, Origin::CHECKER)?;
            occurring(kernel, &body, range, under, found)?;
        }
        ValueKind::TupleTy(telescope, _) => {
            occurring_telescope(kernel, telescope, range, depth, found)?;
        }
        ValueKind::Tuple(parts) | ValueKind::TypeCon(_, parts) | ValueKind::Ctor(_, parts) => {
            for part in parts {
                occurring(kernel, part, range, depth, found)?;
            }
        }
        ValueKind::Array(..) | ValueKind::Frame(_) | ValueKind::FieldAt(..) => {
            for part in value.memory_parts() {
                occurring(kernel, &part, range, depth, found)?;
            }
        }
        ValueKind::Fix(_, env, spine) => {
            for held in env.values() {
                occurring(kernel, &held, range, depth, found)?;
            }
            spine_of = spine;
        }
    }
    for elim in spine_of {
        match elim {
            Elim::App(args) => {
                for arg in args {
                    occurring(kernel, arg, range, depth, found)?;
                }
            }
            Elim::Proj(_) => {}
            Elim::Match(_, env) => {
                for held in env.values() {
                    occurring(kernel, &held, range, depth, found)?;
                }
            }
        }
    }
    Ok(())
}

/// The types of the binders of a telescope, each under variables for the
/// ones before it, read by [`occurring`]. It gives the variables.
fn occurring_telescope(
    kernel: &mut Kernel,
    telescope: &Telescope,
    range: (Lvl, Lvl),
    depth: Lvl,
    found: &mut BTreeSet<Lvl>,
) -> Result<Vec<Value>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let vars = fresh(depth, list.len());
    for (number, binder) in list.iter().enumerate() {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let ty = binder_type(kernel, telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(number)));
        occurring(kernel, &ty, range, under, found)?;
    }
    Ok(vars)
}

/// A length as a count of binders. No telescope is `u32::MAX` long.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// True when `candidate` is the type of the cell of field `number` of the
/// record (`lang.md` 2.10): the type of the field when it mentions nothing,
/// and otherwise a some-type, the tuple type of what it mentions, each
/// erased, in order, and of the field as its value.
fn is_cell_type(
    kernel: &mut Kernel,
    record: &Record,
    number: usize,
    candidate: &Value,
) -> Result<bool, Refusal> {
    let (Some((_, field_ty)), Some(field), Some(mentioned)) = (
        record.vars.get(number),
        record.fields.get(number),
        record.mentions.get(number),
    ) else {
        return Ok(false);
    };
    let depth = record.depth();
    if mentioned.is_empty() {
        return conv(kernel, depth, candidate, field_ty);
    }
    let candidate = whnf(kernel, candidate)?;
    let ValueKind::TupleTy(telescope, None) = candidate.kind() else {
        return Ok(false);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let Some((last, left_out)) = some_type(kernel, telescope, &list) else {
        return Ok(false);
    };
    if left_out.len() != mentioned.len() {
        return Ok(false);
    }
    let vars = fresh(depth, list.len());
    // Each thing mentioned is read as the binder that stands for it.
    let mut renamed: BTreeMap<Lvl, Value> = BTreeMap::new();
    for (place, (binder, slot)) in left_out.iter().zip(mentioned).enumerate() {
        let Some((var, ty)) = record.slot(*slot) else {
            return Ok(false);
        };
        let wanted = eval::substitute(kernel, ty, &renamed)?;
        let earlier = vars.get(..place).unwrap_or(&[]);
        let given = binder_type(kernel, telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(place)));
        if !conv(kernel, under, &given, &wanted)? {
            return Ok(false);
        }
        if let (Some(lvl), Some(stands)) = (level_of(var), vars.get(place)) {
            renamed.insert(lvl, stands.clone());
        }
    }
    if last.written != field.written {
        return Ok(false);
    }
    let wanted = eval::substitute(kernel, field_ty, &renamed)?;
    let earlier = vars.get(..left_out.len()).unwrap_or(&[]);
    let given = binder_type(kernel, telescope, last, earlier)?;
    let under = Lvl(depth.0.saturating_add(count(left_out.len())));
    conv(kernel, under, &given, &wanted)
}

/// A binder of a tuple type that typing computed: its type is kept beside
/// it, so the term it names is one the store does not hold.
fn made_binder(name: lus_core::ids::Name, written: Written) -> Binder {
    Binder::new(name, TermId::new(u32::MAX), written, false)
}

/// The tuple type of fields of those types, in order, each under the
/// variables `first`, `first + 1`, and so on for the fields before it, with
/// what is written at the head of each.
fn made_tuple(binders: Vec<Binder>, first: Lvl, types: Vec<Value>, some: bool) -> Value {
    let telescope = Telescope::of_made(Made {
        binders,
        first,
        types,
        some,
    });
    Value::new(ValueKind::TupleTy(telescope, None))
}

/// The type of the cell of field `number` of the record (`lang.md` 2.10):
/// the type of the field when it mentions nothing, and otherwise a
/// some-type, the tuple type of what it mentions, each erased, in order,
/// and of the field as its value. It is the type [`is_cell_type`] accepts.
fn cell_type(
    kernel: &mut Kernel,
    record: &Record,
    number: usize,
    at: Origin,
) -> Result<Value, Refusal> {
    let (Some((_, field_ty)), Some(field), Some(mentioned)) = (
        record.vars.get(number),
        record.fields.get(number),
        record.mentions.get(number),
    ) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if mentioned.is_empty() {
        return Ok(field_ty.clone());
    }
    let first = eval::placeholders(kernel, count(mentioned.len() + 1), at)?;
    let mut renamed: BTreeMap<Lvl, Value> = BTreeMap::new();
    let mut made = Vec::with_capacity(mentioned.len() + 1);
    let mut types = Vec::with_capacity(mentioned.len() + 1);
    for (place, slot) in mentioned.iter().enumerate() {
        let Some((var, ty)) = record.slot(*slot) else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        types.push(eval::substitute(kernel, ty, &renamed)?);
        made.push(made_binder(field.name, Written::Ghost));
        if let Some(lvl) = level_of(var) {
            let stands = Value::var(Lvl(first.0.saturating_add(count(place))));
            renamed.insert(lvl, stands);
        }
    }
    types.push(eval::substitute(kernel, field_ty, &renamed)?);
    made.push(made_binder(field.name, field.written));
    Ok(made_tuple(made, first, types, true))
}

/// The value of a record that a full content holds: the parameters left
/// out, when its type is a some-type, and each field.
struct Instance {
    /// What each variable of the record stands for.
    values: BTreeMap<Lvl, Value>,
}

impl Instance {
    /// Reads `value`, a value of the type the record was read from.
    fn of(kernel: &mut Kernel, record: &Record, value: &Value) -> Result<Instance, Refusal> {
        let at = Origin::CHECKER;
        let mut values = BTreeMap::new();
        let mut whole = value.clone();
        if !record.outs.is_empty() {
            for (number, (var, _)) in record.outs.iter().enumerate() {
                let given = eval::project(kernel, value, count(number), at)?;
                if let Some(lvl) = level_of(var) {
                    values.insert(lvl, given);
                }
            }
            whole = eval::project(kernel, value, count(record.outs.len()), at)?;
        }
        let whole = whnf(kernel, &whole)?;
        for (number, (var, _)) in record.vars.iter().enumerate() {
            let given = eval::project(kernel, &whole, count(number), at)?;
            if let Some(lvl) = level_of(var) {
                values.insert(lvl, given);
            }
        }
        Ok(Instance { values })
    }

    fn slot(&self, record: &Record, slot: Slot) -> Option<Value> {
        let (var, _) = record.slot(slot)?;
        self.values.get(&level_of(var)?).cloned()
    }
}

/// What a cut gives for one field that is not erased.
enum Piece {
    /// The access to the cell of a field in the program, by its number.
    Cell(usize),
    /// A `tracked` field of the content, by the type it comes out at.
    Token(Value),
}

/// An access to a record, taken apart: what a cut of it gives, and what a
/// mend to it takes.
struct Cutting {
    record: Record,
    /// The value the content holds, or `None` for `.Uninit`.
    instance: Option<Instance>,
    /// The address of the record.
    at: Value,
    /// The part of the access.
    part: Value,
    /// What stands for each field that is not erased, in order.
    pieces: Vec<Piece>,
}

/// Takes apart `Access(ty, at, content, part)` (`lang.md` 2.10). The content
/// is `.Uninit` or `.Init(v)` (`unreadable` otherwise). One access stands
/// for each field in the program. A `tracked` field of a full content comes
/// out as itself when the part is 1; below 1 only an `Access` or an `Alloc`
/// does, at its part scaled by the part of the cell, and a content that
/// holds any other token is `Why::NoPart`.
fn cutting(
    kernel: &mut Kernel,
    cx: &Context,
    parts: [&Value; 4],
    unreadable: Why,
    origin: Origin,
) -> Result<Cutting, Refusal> {
    let [ty, at, content, part] = parts;
    let Some(record) = record_of(kernel, cx, ty)? else {
        return Err(kernel.refuse(origin, unreadable));
    };
    let instance = match held(kernel, content)? {
        Some(Held::Empty) => None,
        Some(Held::Full(value)) => Some(Instance::of(kernel, &record, &value)?),
        None => return Err(kernel.refuse(origin, unreadable)),
    };
    let entire = is_whole(kernel, cx.depth(), part)?;
    let mut pieces = Vec::new();
    for (number, class) in record.classes.iter().enumerate() {
        match class {
            Class::Zero => {}
            Class::One | Class::Many => pieces.push(Piece::Cell(number)),
            // An empty cell holds no token.
            Class::Tracked => {
                let (Some(instance), Some((_, field_ty))) = (&instance, record.vars.get(number))
                else {
                    continue;
                };
                let token = eval::substitute(kernel, field_ty, &instance.values)?;
                let token = if entire {
                    token
                } else {
                    match scaled(kernel, &token, part, origin)? {
                        Some(scaled) => scaled,
                        None => return Err(kernel.refuse(origin, Why::NoPart)),
                    }
                };
                pieces.push(Piece::Token(token));
            }
        }
    }
    Ok(Cutting {
        record,
        instance,
        at: at.clone(),
        part: part.clone(),
        pieces,
    })
}

/// The type a token of type `token` comes out at from a content whose
/// access has the part `outer`, below 1: an `Access` or an `Alloc` at
/// `part_of(outer, inner)`, and `None` for a token with no part (`lang.md`
/// 2.10).
fn scaled(
    kernel: &mut Kernel,
    token: &Value,
    outer: &Value,
    at: Origin,
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let part_of = named(kernel, builtins.part_of, at)?;
    let scale = |inner: &Value| applied_to(part_of, vec![outer.clone(), inner.clone()]);
    for former in [builtins.access, builtins.alloc] {
        let (Some(id), Some(args)) = (former, arguments(kernel, token, former, 4)?) else {
            continue;
        };
        let [first, second, third, inner] = args.as_slice() else {
            continue;
        };
        let args = vec![first.clone(), second.clone(), third.clone(), scale(inner)];
        return Ok(Some(applied_to(id, args)));
    }
    Ok(None)
}

/// True when a token of type `given`, read under `depth` variables, is
/// what the cut gives for `piece`.
fn fits(
    kernel: &mut Kernel,
    depth: Lvl,
    cut: &Cutting,
    piece: &Piece,
    given: &Value,
    at: Origin,
) -> Result<bool, Refusal> {
    let number = match piece {
        Piece::Token(token) => return conv(kernel, depth, given, token),
        Piece::Cell(number) => *number,
    };
    let access = kernel.signature.builtins().access;
    let Some(args) = arguments(kernel, given, access, 4)? else {
        return Ok(false);
    };
    let [cell_ty, cell_at, content, part] = args.as_slice() else {
        return Ok(false);
    };
    if !is_cell_type(kernel, &cut.record, number, cell_ty)? {
        return Ok(false);
    }
    let field_at = Value::new(ValueKind::FieldAt(cut.at.clone(), count(number)));
    if !conv(kernel, depth, cell_at, &field_at)? || !conv(kernel, depth, part, &cut.part)? {
        return Ok(false);
    }
    let wanted = cell_content(kernel, cut, number, cell_ty, at)?;
    conv(kernel, depth, content, &wanted)
}

/// The content of the cell of field `number`, of type `cell_ty`: `.Uninit`
/// in an empty record, and otherwise `.Init` of the field, with what its
/// type mentions before it when the cell has the type of a some-type.
fn cell_content(
    kernel: &mut Kernel,
    cut: &Cutting,
    number: usize,
    cell_ty: &Value,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(instance) = &cut.instance else {
        return uninit(kernel, cell_ty, at);
    };
    let malformed = kernel.refuse(at, Why::Malformed);
    let field = instance
        .slot(&cut.record, Slot::Field(number))
        .ok_or(malformed)?;
    let mentioned = cut.record.mentions.get(number).ok_or(malformed)?;
    if mentioned.is_empty() {
        return init(kernel, cell_ty, field, at);
    }
    let mut parts = Vec::with_capacity(mentioned.len() + 1);
    for slot in mentioned {
        parts.push(instance.slot(&cut.record, *slot).ok_or(malformed)?);
    }
    parts.push(field);
    init(kernel, cell_ty, Value::new(ValueKind::Tuple(parts)), at)
}

// ---- typing ---------------------------------------------------------------------

/// A form that makes or takes a token stands in code only (rule 6 of
/// `lang.md` 1.3): never in an erased position.
fn in_code(kernel: &Kernel, cx: &Context, at: Origin) -> Result<(), Refusal> {
    if cx.position() == Position::Erased {
        return Err(kernel.refuse(at, Why::Action));
    }
    Ok(())
}

/// A cell of a local lives in the frame, so it is made and ended where code
/// is: in a position that runs, outside a tracked function (`lang.md` 2.5,
/// 2.10).
fn in_frame(kernel: &Kernel, cx: &Context, at: Origin) -> Result<(), Refusal> {
    if cx.position() != Position::Runtime || cx.in_tracked_function() {
        return Err(kernel.refuse(at, Why::Action));
    }
    Ok(())
}

/// The form a term is, when it is one.
pub(crate) fn form_of(kernel: &Kernel, term: TermId) -> Option<Form> {
    match kernel.store.term(term)? {
        Term::Form(id) => kernel.store.form(id),
        _ => None,
    }
}

/// The type of a form, read off its parts: a `Part` literal, the type of a
/// frame mark, the end of a cell, a cut, a mend, the address of a field, and
/// the two erased readings of a string literal. The cell of a local stands
/// as the value of a binding only (`Why::FrameMark` here).
pub(crate) fn type_of_form(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(form) = form_of(kernel, term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let builtins = *kernel.signature.builtins();
    match form {
        Form::Part(numerator, denominator) => {
            let store = kernel.store;
            let (Some(numerator), Some(denominator)) =
                (store.nat(numerator), store.nat(denominator))
            else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            if part_value(numerator, denominator).is_none() {
                return Err(kernel.refuse(at, Why::Malformed));
            }
            let part = named(kernel, builtins.part, at)?;
            Ok(Value::new(ValueKind::Global(part, Vec::new())))
        }
        Form::Frame(cell) => {
            let ty = type_of(kernel, &cx.erased(), cell)?;
            if arguments(kernel, &ty, builtins.ref_type, 1)?.is_none() {
                return Err(kernel.refuse_at(cell, Why::Mismatch));
            }
            let level = kernel.levels.fresh();
            Ok(Value::new(ValueKind::Sort(level, SortClass::Tracked)))
        }
        Form::End(frame, access) => end_type(kernel, cx, frame, access, at),
        Form::Field(record, field, _) => field_type(kernel, cx, record, field, None, at),
        Form::Mend(content, parts) => mend_type(kernel, cx, content, parts, at),
        // The literal is its bytes in an erased position only: in code it
        // is the address of them (`lang.md` 2.11).
        Form::Bytes(_) => {
            if cx.position() != Position::Erased {
                return Err(kernel.refuse(at, Why::ErasedUse));
            }
            let text = named(kernel, builtins.str_type, at)?;
            Ok(Value::new(ValueKind::Global(text, Vec::new())))
        }
        // The literal is the address of its bytes, and nobody writes or
        // frees them (`lang.md` 2.11).
        Form::Frozen(id) => {
            let text = named(kernel, builtins.str_type, at)?;
            let frozen = named(kernel, builtins.frozen, at)?;
            let text = Value::new(ValueKind::Global(text, Vec::new()));
            let bytes = Value::new(ValueKind::Bytes(id));
            let content = init(kernel, &text, bytes, at)?;
            let literal = Value::new(ValueKind::Str(id));
            Ok(applied_to(frozen, vec![text, literal, content]))
        }
        // `.ref` of a constant is the address of its value in read-only
        // static data (`lang.md` 2.15).
        Form::ConstantRef(global) => {
            let ty = constant_type(kernel, cx, global, at)?;
            let ref_type = named(kernel, builtins.ref_type, at)?;
            Ok(applied_to(ref_type, vec![ty]))
        }
        // The address of a constant comes with its `Frozen`, wherever it is
        // made: the cell holds the value of the constant, and nobody writes
        // or frees it (`lang.md` 2.15, 4.6). An array in an erased position
        // is the list of the contents of its cells, all full (2.10).
        Form::ConstantFrozen(global) => {
            let ty = constant_type(kernel, cx, global, at)?;
            let frozen = named(kernel, builtins.frozen, at)?;
            let value = Value::new(ValueKind::Global(global, Vec::new()));
            let normal = whnf(kernel, &ty)?;
            let held = match normal.kind() {
                ValueKind::Array(elem, _) => {
                    let contents = named(kernel, builtins.contents, at)?;
                    applied_to(contents, vec![elem.clone(), value])
                }
                _ => value,
            };
            let content = init(kernel, &ty, held, at)?;
            let address = Value::new(ValueKind::ConstantAt(global));
            Ok(applied_to(frozen, vec![ty, address, content]))
        }
        Form::Cut(access) => cut_type(kernel, cx, access, at),
        // The cell of a local is the cell of a binding: its frame mark is
        // taken by the end of that cell, in the body of the binding, and by
        // nothing else (`lang.md` 2.10). Anywhere else the mark has no end.
        Form::Cell(_) => Err(kernel.refuse(at, Why::FrameMark)),
    }
}

/// The type of the constant `global` (`lang.md` 2.15): a top-level definition
/// that is a value in the program. So it has a value, it is no function, and
/// its type is of class `1` or `*`: what is erased is not in static data.
/// The name of a cell of static memory, and a declared value of type
/// `Ref(T)`, is a constant whose value is the address it names: it is
/// declared with no body, and its type is a `Ref`.
fn constant_type(
    kernel: &mut Kernel,
    cx: &Context,
    global: GlobalId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.global(global) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let defined = decl.kind == GlobalKind::Def && decl.body.is_some();
    let named = decl.kind == GlobalKind::Extern
        && decl.body.is_none()
        && crate::statics::points_to(kernel, global)?.is_some();
    if !defined && !named {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    crate::ending::mention_in(kernel, cx, global, at)?;
    let ty = typing::global_type(kernel, global, at)?;
    let normal = whnf(kernel, &ty)?;
    if matches!(normal.kind(), ValueKind::Pi(..)) {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    match class::class_of(kernel, cx, &ty)? {
        Class4::One | Class4::Many => Ok(ty),
        _ => Err(kernel.refuse(at, Why::Class)),
    }
}

/// The type of the cut by field of an access to a record (`lang.md` 2.10):
/// the tuple of the shell of the record and of what [`cutting`] gives for
/// each field that is not erased, in order. A field that is a token writes
/// no mark: an `Access` and a `Shell` are of class `tracked` by their type.
fn cut_type(
    kernel: &mut Kernel,
    cx: &Context,
    access: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    in_code(kernel, cx, at)?;
    let builtins = *kernel.signature.builtins();
    let access_ty = type_of(kernel, cx, access)?;
    if let Some(args) = arguments(kernel, &access_ty, builtins.device, 3)? {
        let cut = device_cutting(kernel, cx, &args, Why::Cut, at)?;
        let mut types = Vec::with_capacity(cut.fields.len());
        for number in &cut.fields {
            let cell_ty = cell_type(kernel, &cut.record, *number, at)?;
            let field_at = Value::new(ValueKind::FieldAt(cut.at.clone(), count(*number)));
            types.push(applied_to(
                cut.device,
                vec![cell_ty, field_at, cut.part.clone()],
            ));
        }
        let first = eval::placeholders(kernel, count(types.len()), at)?;
        let name = lus_core::ids::Name(0);
        let made = types
            .iter()
            .map(|_| made_binder(name, Written::None))
            .collect();
        return Ok(made_tuple(made, first, types, false));
    }
    let Some(args) = arguments(kernel, &access_ty, builtins.access, 4)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let [ty, record_at, content, part] = args.as_slice() else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let cut = cutting(kernel, cx, [ty, record_at, content, part], Why::Cut, at)?;
    let shell_id = named(kernel, builtins.shell, at)?;
    let mut types = vec![applied_to(shell_id, args.clone())];
    for piece in &cut.pieces {
        types.push(match piece {
            Piece::Token(token) => token.clone(),
            Piece::Cell(number) => {
                let cell_ty = cell_type(kernel, &cut.record, *number, at)?;
                let field_at = Value::new(ValueKind::FieldAt(cut.at.clone(), count(*number)));
                let content = cell_content(kernel, &cut, *number, &cell_ty, at)?;
                access_to(kernel, [cell_ty, field_at, content, cut.part.clone()], at)?
            }
        });
    }
    // No piece of a cut speaks of another, so no type names a binder.
    let first = eval::placeholders(kernel, count(types.len()), at)?;
    let name = lus_core::ids::Name(0);
    let made = types
        .iter()
        .map(|_| made_binder(name, Written::None))
        .collect();
    Ok(made_tuple(made, first, types, false))
}

/// Checks a form against the type `expected` that its place states, piece
/// by piece, and says whether `term` was one: the cell of a local, which
/// stands only as the value of a binding (`binding`), a cut, and the address
/// of a field.
pub(crate) fn checked(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
    binding: bool,
) -> Result<bool, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    match form_of(kernel, term) {
        Some(Form::Cell(ty)) => {
            if !binding {
                return Err(kernel.refuse(at, Why::FrameMark));
            }
            check_cell(kernel, cx, ty, expected, at)?;
        }
        Some(Form::Cut(access)) => check_cut(kernel, cx, access, expected, at)?,
        Some(Form::Field(record, field, _)) => {
            field_type(kernel, cx, record, field, Some(expected), at)?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}

/// The binders of the tuple type a form is checked against, with nothing
/// written at the head of any, and their variables.
fn given_tuple(
    kernel: &mut Kernel,
    cx: &Context,
    expected: &Value,
    at: Origin,
) -> Result<(Telescope, Vec<Binder>, Vec<Value>), Refusal> {
    let normal = whnf(kernel, expected)?;
    let ValueKind::TupleTy(telescope, None) = normal.kind() else {
        return Err(kernel.refuse(at, Why::Mismatch));
    };
    let list = binders(kernel, telescope, at)?;
    if list.iter().any(|binder| binder.written != Written::None) {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    let vars = fresh(cx.depth(), list.len());
    Ok((telescope.clone(), list, vars))
}

/// The cell of a local of type `ty` (`lang.md` 2.10): a type in the program.
/// It gives an address, the whole access to the cell, empty, and the frame
/// mark of the cell.
fn check_cell(
    kernel: &mut Kernel,
    cx: &Context,
    ty: TermId,
    expected: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    in_frame(kernel, cx, at)?;
    typing::is_type(kernel, &cx.erased(), ty)?;
    let ty = eval(kernel, cx.env(), ty)?;
    let in_program = matches!(
        class::class_of(kernel, cx, &ty)?.counted(),
        Class::One | Class::Many
    );
    if !in_program {
        return Err(kernel.refuse(at, Why::Cell));
    }
    let (telescope, list, vars) = given_tuple(kernel, cx, expected, at)?;
    let ([address, access, frame], Some(cell)) = (list.as_slice(), vars.first()) else {
        return Err(kernel.refuse(at, Why::Mismatch));
    };
    let depth = cx.depth();
    let wanted = [
        ref_to(kernel, ty.clone(), at)?,
        access_to(
            kernel,
            [ty.clone(), cell.clone(), uninit(kernel, &ty, at)?, whole()],
            at,
        )?,
        Value::new(ValueKind::Frame(cell.clone())),
    ];
    for (number, (binder, wanted)) in [address, access, frame]
        .into_iter()
        .zip(&wanted)
        .enumerate()
    {
        let earlier = vars.get(..number).unwrap_or(&[]);
        let given = binder_type(kernel, &telescope, binder, earlier)?;
        let under = Lvl(depth.0.saturating_add(count(number)));
        if !conv(kernel, under, &given, wanted)? {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
    }
    Ok(())
}

/// The end of the cell of a local (`lang.md` 2.10): the frame mark of the
/// cell, read off the binding of the cell itself, and the access to that
/// cell at part 1, with a content that may die: `.Uninit`, or of class `*`.
fn end_type(
    kernel: &mut Kernel,
    cx: &Context,
    frame: TermId,
    access: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    in_frame(kernel, cx, at)?;
    if !is_frame_mark(kernel, cx, frame) {
        return Err(kernel.refuse_at(frame, Why::FrameMark));
    }
    let builtins = *kernel.signature.builtins();
    let frame_ty = type_of(kernel, cx, frame)?;
    let frame_ty = whnf(kernel, &frame_ty)?;
    let ValueKind::Frame(cell) = frame_ty.kind() else {
        return Err(kernel.refuse_at(frame, Why::Mismatch));
    };
    let access_ty = type_of(kernel, cx, access)?;
    let Some(args) = arguments(kernel, &access_ty, builtins.access, 4)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let [ty, access_at, content, part] = args.as_slice() else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let depth = cx.depth();
    if !conv(kernel, depth, access_at, cell)? {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    }
    if !is_whole(kernel, depth, part)? {
        return Err(kernel.refuse_at(access, Why::Whole));
    }
    let empty = matches!(held(kernel, content)?, Some(Held::Empty));
    if !empty && class::class_of(kernel, cx, ty)? != Class4::Many {
        return Err(kernel.refuse_at(access, Why::Dies));
    }
    match builtins.unit {
        Some(unit) => Ok(Value::new(ValueKind::TypeCon(unit, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when `term` is the frame mark of a cell bound in scope: the field
/// [`CELL_FRAME`] of a variable that a binding of the cell of a local binds.
/// Such a variable stands for a value the form made, and typing knows the
/// binding by its value. A walk that reads the term again, in a context
/// that keeps the value and not the binding, is answered by the value.
fn is_frame_mark(kernel: &Kernel, cx: &Context, term: TermId) -> bool {
    let store = kernel.store;
    let Some(Term::Proj(base, CELL_FRAME, _)) = store.term(term) else {
        return false;
    };
    let Some(Term::Var(ix)) = store.term(base) else {
        return false;
    };
    let Some(lvl) = Lvl::of_index(cx.depth(), ix) else {
        return false;
    };
    let made = cx
        .at_level(lvl)
        .and_then(|local| local.definition.as_ref())
        .and_then(level_of)
        .is_some_and(|made| made.0 >= FIRST_PLACEHOLDER);
    match cx.closedness(lvl) {
        Closedness::As(value, _) => made && matches!(form_of(kernel, value), Some(Form::Cell(_))),
        _ => made,
    }
}

/// Checks that the body of the binding of a cell of a local uses the binder
/// through its fields only, and the frame mark only as what an end takes
/// (`Why::FrameMark`): the mark is the right to end the cell, used by the
/// end of that cell and nowhere else (`lang.md` 2.10). That it is used once
/// is the count of uses.
pub(crate) fn frame_mark_ends(kernel: &Kernel, body: TermId) -> Result<(), Refusal> {
    let store = kernel.store;
    // Each entry is a term and the index the binder has there.
    let mut todo: Vec<(TermId, u32)> = vec![(body, 0)];
    let mut seen: BTreeSet<(TermId, u32)> = BTreeSet::new();
    while let Some((term, binder)) = todo.pop() {
        if !seen.insert((term, binder)) {
            continue;
        }
        let Some(node) = store.term(term) else {
            return Err(kernel.refuse_at(term, Why::Malformed));
        };
        let is_binder = |part: TermId| store.term(part) == Some(Term::Var(Ix(binder)));
        match node {
            Term::Var(ix) if ix.0 == binder => {
                return Err(kernel.refuse_at(term, Why::FrameMark));
            }
            Term::Proj(base, field, _) if is_binder(base) => {
                if field == CELL_FRAME {
                    return Err(kernel.refuse_at(term, Why::FrameMark));
                }
                continue;
            }
            Term::Form(id) => {
                if let Some(Form::End(frame, access)) = store.form(id)
                    && let Some(Term::Proj(base, CELL_FRAME, _)) = store.term(frame)
                    && is_binder(base)
                {
                    todo.push((access, binder));
                    continue;
                }
            }
            // A decided hole is closed over the locals its goal and its
            // hypotheses mention and applied to them (`lang.md` section 3).
            // It uses none of them.
            Term::App(head, args) if matches!(store.term(head), Some(Term::Decided(_))) => {
                for &arg in store.terms(args) {
                    if !ending::in_scope_of_hole(store, head, arg) {
                        todo.push((arg, binder));
                    }
                }
                continue;
            }
            _ => {}
        }
        let Some(parts) = ending::parts(store, kernel.signature, node) else {
            return Err(kernel.refuse_at(term, Why::Malformed));
        };
        for part in parts {
            if part.edge != ending::Edge::Closed {
                todo.push((part.term, binder.saturating_add(part.under)));
            }
        }
    }
    Ok(())
}

/// The address of a field (`lang.md` 2.10): from the `Ref` of a record to
/// the `Ref` of the cell of one of its fields in the program (`Why::Cell`
/// else). The type of the cell is checked against `expected` when the place
/// states one, and read off the field otherwise ([`cell_type`]).
fn field_type(
    kernel: &mut Kernel,
    cx: &Context,
    record: TermId,
    field: u32,
    expected: Option<&Value>,
    at: Origin,
) -> Result<Value, Refusal> {
    let reference = kernel.signature.builtins().ref_type;
    let record_ty = type_of(kernel, cx, record)?;
    let Some(args) = arguments(kernel, &record_ty, reference, 1)? else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let [pointee] = args.as_slice() else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let Some(read) = record_of(kernel, cx, pointee)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let number = field as usize;
    let in_program = matches!(read.classes.get(number), Some(Class::One | Class::Many));
    if !in_program {
        return Err(kernel.refuse(at, Why::Cell));
    }
    match expected {
        Some(expected) => {
            let Some(args) = arguments(kernel, expected, reference, 1)? else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            let [cell_ty] = args.as_slice() else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            if !is_cell_type(kernel, &read, number, cell_ty)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            Ok(expected.clone())
        }
        None => {
            let cell = cell_type(kernel, &read, number, at)?;
            ref_to(kernel, cell, at)
        }
    }
}

/// The cut by field of an access to a record (`lang.md` 2.10), checked
/// against the tuple type its place states: the shell of the record, then
/// what [`cutting`] gives for each field that is not erased, in order.
fn check_cut(
    kernel: &mut Kernel,
    cx: &Context,
    access: TermId,
    expected: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    in_code(kernel, cx, at)?;
    let builtins = *kernel.signature.builtins();
    let access_ty = type_of(kernel, cx, access)?;
    if let Some(args) = arguments(kernel, &access_ty, builtins.device, 3)? {
        let cut = device_cutting(kernel, cx, &args, Why::Cut, at)?;
        let (telescope, list, vars) = given_tuple(kernel, cx, expected, at)?;
        if list.len() != cut.fields.len() {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
        // No piece speaks of another, as in the cut of an access.
        let under = Lvl(cx.depth().0.saturating_add(count(list.len())));
        for (place, (binder, number)) in list.iter().zip(&cut.fields).enumerate() {
            let earlier = vars.get(..place).unwrap_or(&[]);
            let given = binder_type(kernel, &telescope, binder, earlier)?;
            let mut named = BTreeSet::new();
            occurring(kernel, &given, (cx.depth(), under), under, &mut named)?;
            if !named.is_empty() || !device_fits(kernel, under, &cut, *number, &given)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
        }
        return Ok(());
    }
    let Some(args) = arguments(kernel, &access_ty, builtins.access, 4)? else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let [ty, record_at, content, part] = args.as_slice() else {
        return Err(kernel.refuse_at(access, Why::Mismatch));
    };
    let cut = cutting(kernel, cx, [ty, record_at, content, part], Why::Cut, at)?;
    let (telescope, list, vars) = given_tuple(kernel, cx, expected, at)?;
    let Some((shell, fields)) = list.split_first() else {
        return Err(kernel.refuse(at, Why::Mismatch));
    };
    if fields.len() != cut.pieces.len() {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    let shell_id = named(kernel, builtins.shell, at)?;
    let wanted = applied_to(shell_id, args.clone());
    let given = binder_type(kernel, &telescope, shell, &[])?;
    // Each piece is read under the variables of the pieces before it. No
    // piece of a cut speaks of another, so a type that names one of them
    // converts with none.
    let under = Lvl(cx.depth().0.saturating_add(count(list.len())));
    if !conv(kernel, under, &given, &wanted)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    for (number, (binder, piece)) in fields.iter().zip(&cut.pieces).enumerate() {
        let earlier = vars.get(..=number).unwrap_or(&[]);
        let given = binder_type(kernel, &telescope, binder, earlier)?;
        let mut named = BTreeSet::new();
        occurring(kernel, &given, (cx.depth(), under), under, &mut named)?;
        if !named.is_empty() || !fits(kernel, under, &cut, piece, &given, at)? {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
    }
    Ok(())
}

/// The mend of an access to a record (`lang.md` 2.10): the content it has
/// then, the shell, and what the cut of that content gives for each field
/// that is not erased, in order (`Why::Mend` else). The content is a value
/// of `Content` of the type of the record, its erased fields included.
/// Either it is the content of the shell, and the mend gives it back at the
/// part of the shell, or the part is 1 (`Why::Whole` else).
fn mend_type(
    kernel: &mut Kernel,
    cx: &Context,
    content: TermId,
    parts: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    in_code(kernel, cx, at)?;
    let builtins = *kernel.signature.builtins();
    let parts = kernel.store.terms(parts);
    let Some((&shell, fields)) = parts.split_first() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let shell_ty = type_of(kernel, cx, shell)?;
    // The mend of a `Device` has no shell: every part is the `Device` of a
    // field, and what stands first is the address of the record.
    if let Some(first) = arguments(kernel, &shell_ty, builtins.device, 3)? {
        return mend_device_type(kernel, cx, content, parts, &first, at);
    }
    let Some(args) = arguments(kernel, &shell_ty, builtins.shell, 4)? else {
        return Err(kernel.refuse_at(shell, Why::Mismatch));
    };
    let [ty, record_at, cut_content, part] = args.as_slice() else {
        return Err(kernel.refuse_at(shell, Why::Mismatch));
    };
    let Some(content_former) = builtins.content else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let content_ty = Value::new(ValueKind::TypeCon(content_former, vec![ty.clone()]));
    check(kernel, &cx.erased(), content, &content_ty)?;
    let content = eval(kernel, cx.env(), content)?;
    let depth = cx.depth();
    if !is_whole(kernel, depth, part)? && !conv(kernel, depth, &content, cut_content)? {
        return Err(kernel.refuse(at, Why::Whole));
    }
    let cut = cutting(kernel, cx, [ty, record_at, &content, part], Why::Mend, at)?;
    if fields.len() != cut.pieces.len() {
        return Err(kernel.refuse(at, Why::Mend));
    }
    for (&field, piece) in fields.iter().zip(&cut.pieces) {
        let given = type_of(kernel, cx, field)?;
        if !fits(kernel, depth, &cut, piece, &given, at)? {
            return Err(kernel.refuse_at(field, Why::Mend));
        }
    }
    access_to(
        kernel,
        [ty.clone(), record_at.clone(), content, part.clone()],
        at,
    )
}

// ---- the `Device` of a record --------------------------------------------------------

/// The `Device` of a record, taken apart (`lang.md` 4.6).
struct DeviceCutting {
    /// `Device` of `device.lus`.
    device: GlobalId,
    record: Record,
    /// The address of the record.
    at: Value,
    /// The part of the `Device`.
    part: Value,
    /// The number of each field in the program, in order.
    fields: Vec<usize>,
}

/// Takes apart `Device(ty, at, part)`, given its three arguments
/// (`lang.md` 4.6): one `Device` stands for each field in the program, at
/// the address of the field and at the same part. A `Device` has no
/// content, so there is no shell, and nothing stands for a field that is
/// erased or a token. A type with no fields, or with none in the program,
/// is not cut (`why`): its mend would make a `Device` from nothing.
fn device_cutting(
    kernel: &mut Kernel,
    cx: &Context,
    args: &[Value],
    why: Why,
    origin: Origin,
) -> Result<DeviceCutting, Refusal> {
    let device = named(kernel, kernel.signature.builtins().device, origin)?;
    let [ty, at, part] = args else {
        return Err(kernel.refuse(origin, Why::Mismatch));
    };
    let Some(record) = record_of(kernel, cx, ty)? else {
        return Err(kernel.refuse(origin, why));
    };
    let fields: Vec<usize> = record
        .classes
        .iter()
        .enumerate()
        .filter(|(_, class)| matches!(class, Class::One | Class::Many))
        .map(|(number, _)| number)
        .collect();
    if fields.is_empty() {
        return Err(kernel.refuse(origin, why));
    }
    Ok(DeviceCutting {
        device,
        record,
        at: at.clone(),
        part: part.clone(),
        fields,
    })
}

/// True when `given` is the `Device` of the field `number` of the record
/// that was taken apart: of the type of its cell, at its address, at the
/// part of the record's.
fn device_fits(
    kernel: &mut Kernel,
    depth: Lvl,
    cut: &DeviceCutting,
    number: usize,
    given: &Value,
) -> Result<bool, Refusal> {
    let Some(args) = arguments(kernel, given, Some(cut.device), 3)? else {
        return Ok(false);
    };
    let [cell_ty, field_at, part] = args.as_slice() else {
        return Ok(false);
    };
    let wanted_at = Value::new(ValueKind::FieldAt(cut.at.clone(), count(number)));
    Ok(is_cell_type(kernel, &cut.record, number, cell_ty)?
        && conv(kernel, depth, field_at, &wanted_at)?
        && conv(kernel, depth, part, &cut.part)?)
}

/// The mend of the `Device` of a record (`lang.md` 4.6): the address of
/// the record, and the `Device` of each field in the program, in order,
/// all at one part (`Why::Mend` else). It gives the `Device` of the record
/// at that part. `first` are the arguments of the type of the first part.
fn mend_device_type(
    kernel: &mut Kernel,
    cx: &Context,
    record: TermId,
    parts: &[TermId],
    first: &[Value],
    at: Origin,
) -> Result<Value, Refusal> {
    let reference = kernel.signature.builtins().ref_type;
    let record_ty = type_of(kernel, &cx.erased(), record)?;
    let Some(pointed) = arguments(kernel, &record_ty, reference, 1)? else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let ([ty], [_, _, part]) = (pointed.as_slice(), first) else {
        return Err(kernel.refuse_at(record, Why::Mismatch));
    };
    let record_at = eval(kernel, cx.env(), record)?;
    let whole = [ty.clone(), record_at, part.clone()];
    let cut = device_cutting(kernel, cx, &whole, Why::Mend, at)?;
    if parts.len() != cut.fields.len() {
        return Err(kernel.refuse(at, Why::Mend));
    }
    let depth = cx.depth();
    for (&given, number) in parts.iter().zip(&cut.fields) {
        let given_ty = type_of(kernel, cx, given)?;
        if !device_fits(kernel, depth, &cut, *number, &given_ty)? {
            return Err(kernel.refuse_at(given, Why::Mend));
        }
    }
    Ok(applied_to(cut.device, whole.to_vec()))
}

// ---- `Splits` ---------------------------------------------------------------------

/// `T` when `fact` is `Splits(T)`.
pub(crate) fn splits_of(kernel: &mut Kernel, fact: &Value) -> Result<Option<Value>, Refusal> {
    let splits = kernel.signature.builtins().splits;
    Ok(arguments(kernel, fact, splits, 1)?.and_then(|args| args.into_iter().next()))
}

/// True when the type `ty`, under the locals of `cx`, splits by the
/// judgment of `lang.md` 3.7: every token a content of it holds, at any
/// depth, has a part. `known` are the facts in scope, each the type of one:
/// a `Splits(T)` among them says it of `T`.
pub(crate) fn splits(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    let mut assumed = Vec::new();
    judge(kernel, cx, ty, known, &mut assumed)
}

/// A type former being looked at, with the parameters that make `Self`.
struct Assumed {
    type_con: TypeConId,
    params: Vec<Option<Value>>,
}

fn judge(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = judge_type(kernel, cx, ty, known, assumed);
    leave(kernel);
    found
}

fn judge_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let normal = whnf(kernel, ty)?;
    let by_rules = match normal.kind() {
        // An `Alloc` has a part. An `Access` to a cell of `U` has one, and
        // its content is split with it. Any other declared type of class
        // `tracked` is a token with no part, and one of class `*`, `1` or
        // `0` holds no token.
        ValueKind::Global(id, spine) if spine.iter().all(|elim| matches!(elim, Elim::App(_))) => {
            if Some(*id) == builtins.access {
                match spine.as_slice() {
                    [Elim::App(args)] => match args.first() {
                        Some(of) => Some(judge(kernel, cx, of, known, assumed)?),
                        None => None,
                    },
                    _ => None,
                }
            } else if Some(*id) == builtins.alloc {
                Some(true)
            } else if kernel.signature.global(*id).map(|decl| decl.kind) == Some(GlobalKind::Extern)
            {
                match class::class_of(kernel, cx, &normal)? {
                    Class4::Many | Class4::One | Class4::Zero => Some(true),
                    Class4::Tracked => Some(false),
                    Class4::Unknown | Class4::Absent | Class4::Once => None,
                }
            } else {
                None
            }
        }
        // A frame mark is a token with no part.
        ValueKind::Frame(_) => Some(false),
        ValueKind::Array(elem, _) => Some(judge(kernel, cx, elem, known, assumed)?),
        ValueKind::Pi(..) | ValueKind::Sort(..) => Some(true),
        ValueKind::TupleTy(telescope, _) => {
            Some(fields_split(kernel, cx, telescope, known, assumed)?)
        }
        ValueKind::TypeCon(id, args) => type_con(kernel, cx, *id, args, known, assumed)?,
        // A type variable `T: * Type` or `T: 0 Type` holds no token.
        ValueKind::Var(..) => match class::class_of(kernel, cx, &normal)? {
            Class4::Many | Class4::Zero => Some(true),
            _ => None,
        },
        _ => None,
    };
    if let Some(answer) = by_rules {
        return Ok(answer);
    }
    // Not decided by looking at the type: a fact in scope says it.
    for fact in known {
        if let Some(of) = splits_of(kernel, fact)?
            && (conv(kernel, cx.depth(), &of, ty)? || conv(kernel, cx.depth(), &of, &normal)?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when the type of every field of a telescope splits. A field written
/// `0` is only mentioned, and holds no token.
fn fields_split(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: &Telescope,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut inner = cx.clone();
    let mut vars = Vec::with_capacity(list.len());
    for binder in &list {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty: ty.clone(),
            definition: None,
        });
        if binder.written != Written::Ghost && !judge(kernel, &inner, &ty, known, assumed)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The rule of a `type`: the type of every field of every constructor
/// splits, `Self` counting as one that does. `None` when the former is short
/// of arguments.
fn type_con(
    kernel: &mut Kernel,
    cx: &Context,
    id: TypeConId,
    args: &[Value],
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<Option<bool>, Refusal> {
    let store = kernel.store;
    let depth = cx.depth();
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (param_telescope, ctors) = (decl.params, decl.ctors.clone());
    let Some(param_binders) = store.telescope(param_telescope).map(<[Binder]>::to_vec) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let arity = param_binders.len() + store.telescope_len(decl.indices) as usize;
    if args.len() != arity {
        return Ok(None);
    }
    let params = args.get(..param_binders.len()).unwrap_or(&[]).to_vec();
    // A value parameter may choose the type of a field, and with it the
    // tokens a content holds, so `Self` is the former at these very
    // parameters, every one of them.
    let key: Vec<Option<Value>> = params.iter().cloned().map(Some).collect();
    for entry in assumed.iter() {
        if entry.type_con == id && size::same_key(kernel, depth, &entry.params, &key)? {
            return Ok(Some(true));
        }
    }
    assumed.push(Assumed {
        type_con: id,
        params: key,
    });
    let mut answer = Ok(true);
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
            answer = Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            break;
        };
        let telescope = Telescope::of_term(Env::new().extend(&params), fields);
        match fields_split(kernel, cx, &telescope, known, assumed) {
            Ok(true) => {}
            other => {
                answer = other;
                break;
            }
        }
    }
    assumed.pop();
    answer.map(Some)
}
