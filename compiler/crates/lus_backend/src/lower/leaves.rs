//! Leaves and layout of a type at an instance: the runtime types a value of
//! it is made of, and how it sits in memory as a C struct (`lang.md` 5). This
//! is where the variant of a type of two constructors or more and the struct
//! of a record are made, and where a type with no layout is found (LUS6002).
//!
//! **What exists.** A field of a constructor or of a tuple type exists by the
//! rule of erasure (`erase.rs`, [`open_fields`]): its mark is `1` or `*`, its
//! type is not `Type` or a family, and its type has a size (`lang.md` 3.3),
//! judged with the parameters of the type given and the fields before it as
//! variables. Only a field that exists has leaves; the others are gone at
//! runtime (`lang.md` 5: a field held at `0` or `tracked` and a field of no
//! size have no representation). So a tuple of an address and its two
//! tokens is the address.
//!
//! **The tag.** A type of two constructors or more that has a size is a
//! variant, whatever its fields: `Option` of a token is used once and needs
//! a tag to tell `.None` from `.Some`, so it is in the program and is one
//! leaf, a variant none of whose constructors holds a leaf (`lang.md` 3.3
//! and rule 2 of 1.3). The same type in a binder held `tracked` is never
//! asked here: it has no tag there (`lang.md` 2.4).
//!
//! **The shapes with no layout** (`lang.md` 5): a type stuck on an erased
//! value; a runtime field whose type mentions a `Type` or a family that the
//! same constructor or tuple binds, like `value` in `any(T: Type, 1 value:
//! T)`, while a `Type` field no runtime field mentions changes nothing about
//! the bytes; a type that holds a value of itself by value, or holds its own
//! former again at a larger type, like `Nest(T)` holding `Nest(Pair(T))`; and
//! an `extern` type the backend does not know. The third is found while the
//! leaves are computed: the same type met again inside its own fields, not
//! behind a `Ptr`, or its former met again at `Type` arguments that are
//! larger, as `types.rs` reads it. A `Nat` index that shrinks and ends is not
//! larger, so `Down(k)` is laid out.
//!
//! **Memory types** (`lang.md` 2.10, 4.6, 5). A `Ref(T)` is one address
//! whatever `T` is, and so is a `Ptr`, whatever allocation it carries. A `ref T` and
//! a `mut T` are one address, the cell they lend, and nothing when `T` has
//! no size; `Str` has no size of its own, so a lend of it is one address and
//! `Str` bare has no layout. `[T; n]` is `n` times `T` in memory, and its
//! leaves are those of `T` once per element, up to what the runtime IR
//! lists (`rir::MOST_LEAVES`); outside a `Ptr` or a lend its `n` has to be
//! closed, or the array has no layout. The layout of a type is read from
//! its shape, so an array too long to be a value still has one.
//!
//! **Declared types** (`lang.md` 2.2 and 5). A declared type of class `*` or
//! `1` has the layout the backend's table gives it. `u64`, `Ref`, `Array`
//! and `Str` are the ones the checker knows by name. The table here has the
//! others, each found by its qualified name: the integer types of
//! `machine.lus` have their width, `u8` to `i64` each under its own name and
//! all eight as `Integer(sign, width)`, whose two arguments are closed at an
//! instance (`lang.md` 2.11 and 2.15); `Byte` of `bytes.lus` is one byte of
//! memory, `Unaligned(T)` of the same file the layout of `T` at alignment 1,
//! with the leaves of `T`, and `Thread(R)` of `threads.lus` one word. A runtime type has a
//! width and no sign, so `u8` and `i8` are one leaf: the sign is in the
//! instruction. The table answers before the rules of size are asked, since
//! it is what gives a declared type its size.
//!
//! **Keys.** Every type is asked with the depth of its scope, and its key
//! folds the variables of that scope (`types.rs`): the leaves of a type do
//! not depend on an erased value, so the type of a field that mentions an
//! earlier field is answered and kept like any other.
//!
//! **Variants and structs** are kept by what they are made of: a variant by
//! its former and the leaves of each constructor, so `Dec(Eq(u64, 1, 2))` and
//! `Dec(Eq(u64, 3, 4))` are one variant, and a struct by its former, or
//! `tuple`, and the layout of each field. A variant is named after its former
//! when no constructor holds a leaf (`Dec`), and after its former and its
//! leaves otherwise (`Option_i64`); a struct after its former. The names go
//! through the rewriting of `names.rs`, and a name that is taken gets `_1`,
//! `_2`, and so on until it is free.

use std::collections::BTreeMap;

use lus_core::check::nosize::no_size;
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::Binder;
use lus_core::value::{Elim, Env, Head, Value};

use super::erase::{Field, Presence, is_type_or_family, open_fields};
use super::facts::LeafFact;
use super::names::rewrite;
use super::types::{TypeKeys, free_levels};
use super::{NoLayout, TypeKey};
use crate::rir::build::{BuildError, Builder};
use crate::rir::{CtorDef, Lay, LayoutId, MOST_LEAVES, Ty, VariantId};

/// How many types may be nested inside one another, by value, while the
/// leaves of one are computed. A type whose former comes back at a larger
/// type is refused before this; the bound catches a growth no place shows
/// alone, and keeps the walk off the end of the stack (LUS9002).
pub const MAX_NESTING: usize = 256;

/// Why a type has no leaves or no layout, or why the question could not be
/// answered.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LeafError {
    /// The type has no layout, for this reason (LUS6002, `lang.md` 5).
    NoLayout(NoLayout),
    /// Types are nested deeper than the walk goes, or a term deeper than the
    /// core reads: a limit of the compiler (LUS9002).
    TooDeep,
    /// The core refused to evaluate, force, compare or quote the type. A
    /// checked program never gives this.
    Core(CoreError),
    /// The builder refused a variant or a struct. The names this module makes
    /// are always names, so this is a defect too.
    Build(BuildError),
    /// The type is in a shape a checked program cannot give it.
    Internal(&'static str),
}

impl LeafError {
    /// True for a defect of the compiler (LUS9003): every error but a type
    /// with no layout and a limit of the compiler.
    pub fn is_internal(&self) -> bool {
        !matches!(self, LeafError::NoLayout(_) | LeafError::TooDeep)
    }
}

impl From<CoreError> for LeafError {
    fn from(error: CoreError) -> Self {
        match error {
            CoreError::TooDeep => LeafError::TooDeep,
            other => LeafError::Core(other),
        }
    }
}

impl From<BuildError> for LeafError {
    fn from(error: BuildError) -> Self {
        LeafError::Build(error)
    }
}

impl From<NoLayout> for LeafError {
    fn from(why: NoLayout) -> Self {
        LeafError::NoLayout(why)
    }
}

/// A type the library declares with no definition, whose layout the
/// backend's table gives (`lang.md` 5), beside the ones the checker knows by
/// name. It is found by its qualified name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Declared {
    /// `Thread(R)` of `threads.lus`: one word, the address of the block that
    /// holds the state and the result of the thread.
    Thread,
    /// One of the eight integer types of `machine.lus` under its own name,
    /// `u8` to `i64`: whether it is signed, and its width.
    Integer(bool, Ty),
    /// `Integer(sign, width)` of `machine.lus`, the former of the eight: its
    /// arguments say which.
    IntegerOf,
    /// `Byte` of `bytes.lus`: one byte of memory, a number or a piece of an
    /// address.
    Byte,
    /// `Unaligned(T)` of `bytes.lus`: `T` at alignment 1, the same bytes at
    /// any address (`lang.md` 2.10).
    Unaligned,
}

impl Declared {
    /// The declared type of this qualified name, `module.name`, if the table
    /// has it.
    pub fn of_name(qualified: &str) -> Option<Declared> {
        match qualified {
            "threads.Thread" => Some(Declared::Thread),
            "machine.u8" => Some(Declared::Integer(false, Ty::I8)),
            "machine.u16" => Some(Declared::Integer(false, Ty::I16)),
            "machine.u32" => Some(Declared::Integer(false, Ty::I32)),
            "machine.u64" => Some(Declared::Integer(false, Ty::I64)),
            "machine.i8" => Some(Declared::Integer(true, Ty::I8)),
            "machine.i16" => Some(Declared::Integer(true, Ty::I16)),
            "machine.i32" => Some(Declared::Integer(true, Ty::I32)),
            "machine.i64" => Some(Declared::Integer(true, Ty::I64)),
            "machine.Integer" => Some(Declared::IntegerOf),
            "bytes.Byte" => Some(Declared::Byte),
            "bytes.Unaligned" => Some(Declared::Unaligned),
            _ => None,
        }
    }
}

/// A variant as it is kept: its former, then each constructor with its
/// leaves.
type VariantEntry = (TypeConId, Vec<(CtorId, Vec<Ty>)>);

/// A struct as it is kept: its former, or `None` for a tuple type, then the
/// layout of each field that exists.
type StructEntry = (Option<TypeConId>, Vec<Lay>);

/// The leaves and the layout of every type the lowering asks about, with the
/// table of keys and the builder of the program they go into. It owns both,
/// since every variant and every struct it makes goes into that program.
#[derive(Default)]
pub struct Leaves {
    keys: TypeKeys,
    builder: Builder,
    /// The declared types of the table, by their global.
    declared: BTreeMap<GlobalId, Declared>,
    /// The leaves of each type, once computed.
    leaves: BTreeMap<TypeKey, Vec<Ty>>,
    /// Why a type has no layout, once found.
    refused: BTreeMap<TypeKey, NoLayout>,
    /// What a place in memory of each type holds.
    lays: BTreeMap<TypeKey, Lay>,
    /// For each record, the number of each field among the fields that
    /// exist.
    indices: BTreeMap<TypeKey, Vec<Option<u32>>>,
    /// Every variant made, by what it is made of.
    variants: BTreeMap<VariantEntry, VariantId>,
    /// Every struct made, by what it is made of.
    structs: BTreeMap<StructEntry, LayoutId>,
    /// The records and variants whose leaves are being computed, outermost
    /// first.
    stack: Vec<Stacked>,
}

/// A record or a variant whose leaves are being computed.
struct Stacked {
    /// Its former, or `None` for a tuple type.
    former: Option<TypeConId>,
    /// Its key.
    key: TypeKey,
    /// The key of each parameter of its former that is a `Type` or a family,
    /// and `None` at every other parameter.
    args: Vec<Option<TypeKey>>,
}

/// What every step of the walk reads: the core, the graph of levels that
/// conversion writes to, and the text of a name.
struct Ask<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
}

/// What a type is made of, read from its head.
enum Shape {
    /// One scalar.
    Scalar(Ty),
    /// Nothing at runtime, though the rules of `lang.md` 3.3 were not asked
    /// about it: a lend of a token (`lang.md` 4.6).
    Empty,
    /// `[T; n]`: the element type and the length, a `Nat` that has to be
    /// closed for the array to have a layout (`lang.md` 2.10).
    Array { of: Value, length: Value },
    /// `Unaligned(T)`: what `T` is made of, at alignment 1.
    Unaligned { of: Value },
    /// A tuple type, or a type of one constructor: its fields in order.
    Record {
        former: Option<TypeConId>,
        args: Vec<Option<TypeKey>>,
        fields: Vec<Field>,
    },
    /// A type of two constructors or more: the fields of each.
    Variant {
        former: TypeConId,
        args: Vec<Option<TypeKey>>,
        ctors: Vec<(CtorId, Vec<Field>)>,
    },
}

impl Leaves {
    /// A table with no type and an empty program.
    pub fn new() -> Self {
        Leaves::default()
    }

    /// A table that starts from the keys another step interned already, so
    /// that both number them alike.
    pub fn with_keys(keys: TypeKeys) -> Self {
        Leaves {
            keys,
            ..Leaves::default()
        }
    }

    /// Finds the declared types of the table among the externs of the
    /// signature. `global_name` gives the qualified name of a global.
    pub fn declare_types(&mut self, cx: &Cx, global_name: &dyn Fn(GlobalId) -> String) {
        let signature = cx.signature();
        for index in 0..signature.global_count() {
            let id = GlobalId::new(index);
            let is_extern = signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Extern);
            if !is_extern {
                continue;
            }
            if let Some(declared) = Declared::of_name(&global_name(id)) {
                self.declared.insert(id, declared);
            }
        }
    }

    /// The declared type of the table a forced type is, applied or not. The
    /// table gives its layout, so the rules of `lang.md` 3.3 are not asked
    /// about it: they give a declared type the size the table gives it.
    fn declared_of(&self, forced: &Value) -> Option<Declared> {
        match forced {
            Value::Rigid(Head::Global(id), spine)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_))) =>
            {
                self.declared.get(id).copied()
            }
            _ => None,
        }
    }

    /// The sign and the width of a type that is one of the integer types of
    /// `machine.lus`: true for a signed one, and the runtime type of its
    /// width. `None` for any other type.
    pub fn integer_of(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        ty: &Value,
    ) -> Result<Option<(bool, Ty)>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        let forced = force(ask.cx, ty.clone())?;
        let Value::Rigid(Head::Global(id), spine) = &forced else {
            return Ok(None);
        };
        match self.declared_of(&forced) {
            Some(Declared::Integer(signed, ty)) if spine.is_empty() => Ok(Some((signed, ty))),
            Some(Declared::IntegerOf) => integer_of_keys(&mut ask, spine).map(Some),
            _ => {
                let word = ask.cx.signature().builtins().u64_type == Some(*id);
                Ok((word && spine.is_empty()).then_some((false, Ty::I64)))
            }
        }
    }

    /// The table of keys.
    pub fn keys(&self) -> &TypeKeys {
        &self.keys
    }

    /// The table of keys, to intern a type of an instance in it.
    pub fn keys_mut(&mut self) -> &mut TypeKeys {
        &mut self.keys
    }

    /// The program being built, with every variant and struct made so far.
    pub fn builder(&self) -> &Builder {
        &self.builder
    }

    /// The program being built, to add functions and symbols to it.
    pub fn builder_mut(&mut self) -> &mut Builder {
        &mut self.builder
    }

    /// The table of keys and the builder, once the walk is done.
    pub fn into_parts(self) -> (TypeKeys, Builder) {
        (self.keys, self.builder)
    }

    /// The leaves of a type that stands under `depth` variables: `[]` for a
    /// type with no size, one leaf for a scalar, a pointer, a lend, a
    /// function type or a variant, the leaves of each field that exists for
    /// a record, and those of the element once per element for an array.
    /// `names` gives the text of a name.
    pub fn leaves_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.leaves_at(&mut ask, depth, ty)
    }

    /// What a place in memory of a type under `depth` variables holds: its
    /// one leaf, an array, or the struct of a record of more leaves, with
    /// nested records nested. A type with no size has none, which is
    /// `NoLayout::NoSize`, and neither has `Str` bare, `NoLayout::BareStr`.
    pub fn lay_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Lay, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.lay_at(&mut ask, depth, ty)
    }

    /// The number of field `field` of a record under `depth` variables among
    /// the fields that exist, which is the field of its struct that
    /// `FieldAddr` names. `None` when that field does not exist, or when the
    /// type is no record. A record of one leaf has no struct: the caller
    /// uses the base address itself for its one field that exists.
    pub fn field_index(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        record: &Value,
        field: u32,
    ) -> Result<Option<u32>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        // A record with no layout has no struct to address into, and one with
        // no size has no field in memory.
        match self.lay_at(&mut ask, depth, record) {
            Ok(_) => {}
            Err(LeafError::NoLayout(NoLayout::NoSize)) => return Ok(None),
            Err(error) => return Err(error),
        }
        let forced = force(ask.cx, record.clone())?;
        let key = self.key_of(&mut ask, depth, &forced)?;
        let table = match self.indices.get(&key) {
            Some(table) => table.clone(),
            None => {
                let Shape::Record {
                    former,
                    args,
                    fields,
                } = self.shape(&mut ask, depth, &forced)?
                else {
                    return Ok(None);
                };
                self.enter(&ask, former, key, args)?;
                let members = self.members(&mut ask, depth, &fields);
                self.stack.pop();
                let table = numbered(&members?);
                self.indices.insert(key, table.clone());
                table
            }
        };
        Ok(table.get(field as usize).copied().flatten())
    }

    /// What each leaf of a type under `depth` variables is as an address
    /// (`lang.md` 2.10 and 4.6): an owned `Ptr` or a lend with the layout of
    /// the cell behind it when that is closed, and nothing for every other
    /// leaf. There is one entry for each of [`Leaves::leaves_of`]. A leaf
    /// inside a variant is nothing: which constructor holds it is known only
    /// at runtime.
    pub fn leaf_facts(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Vec<LeafFact>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        let leaves = self.leaves_at(&mut ask, depth, ty)?;
        let found = self.facts_at(&mut ask, depth, ty, 0)?;
        // Anything else is a shape the two walks read differently, and no
        // fact is always sound.
        if found.len() != leaves.len() {
            return Ok(vec![LeafFact::None; leaves.len()]);
        }
        Ok(found)
    }

    fn facts_at(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        ty: &Value,
        rec: usize,
    ) -> Result<Vec<LeafFact>, LeafError> {
        if rec >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force(ask.cx, ty.clone())?;
        let leaves = self.leaves_at(ask, depth, &forced)?;
        if leaves.is_empty() {
            return Ok(Vec::new());
        }
        let builtins = *ask.cx.signature().builtins();
        // The handle of a thread says nothing of a cell, and a number and
        // a byte are no address.
        if self.declared_of(&forced).is_some() {
            return Ok(vec![LeafFact::None; leaves.len()]);
        }
        match &forced {
            Value::Rigid(Head::Global(id), spine) if builtins.ptr == Some(*id) => {
                let pointee = match spine.as_slice() {
                    [Elim::App(args)] => args.first().cloned(),
                    _ => None,
                };
                let lay = match pointee {
                    Some(pointee) => self.cell_lay(ask, depth, &pointee)?,
                    None => None,
                };
                Ok(vec![LeafFact::Owned(lay)])
            }
            Value::Lent(_, parts) => {
                let lay = self.cell_lay(ask, depth, &parts.0)?;
                Ok(vec![LeafFact::Lent(lay)])
            }
            // A `Ref` is never null, and says nothing of its cell: the right
            // to use it is a token, which no signature shows (`lang.md` 5).
            Value::Rigid(Head::Global(id), _) if builtins.ref_type == Some(*id) => {
                Ok(vec![LeafFact::Address])
            }
            Value::Array(parts) => {
                let one = self.facts_at(ask, depth, &parts.0, next)?;
                if one.is_empty() {
                    return Ok(vec![LeafFact::None; leaves.len()]);
                }
                let times = leaves.len() / one.len();
                let mut out = Vec::with_capacity(leaves.len());
                for _ in 0..times {
                    out.extend(one.iter().cloned());
                }
                Ok(out)
            }
            Value::TupleTy(..) | Value::TypeCon(..) => match self.shape(ask, depth, &forced)? {
                Shape::Record { fields, .. } => {
                    let under = above(&fields, depth);
                    let mut out = Vec::with_capacity(leaves.len());
                    for field in fields.iter().filter(|field| field.presence.exists()) {
                        out.extend(self.facts_at(ask, under, &field.ty, next)?);
                    }
                    Ok(out)
                }
                _ => Ok(vec![LeafFact::None; leaves.len()]),
            },
            _ => Ok(vec![LeafFact::None; leaves.len()]),
        }
    }

    /// The layout of the cell a `Ptr` or a lend points to, when it has a
    /// closed one: `Str`, an array whose length runs, and a type of no size
    /// have none, and the address says nothing of its bytes.
    fn cell_lay(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Option<Lay>, LeafError> {
        // The cell is laid out on its own: a record may point to itself.
        let saved = std::mem::take(&mut self.stack);
        let found = self.lay_at(ask, depth, ty);
        self.stack = saved;
        match found {
            Ok(lay) => Ok(Some(lay)),
            Err(LeafError::NoLayout(_) | LeafError::TooDeep) => Ok(None),
            Err(error) => Err(error),
        }
    }

    // ---- leaves ------------------------------------------------------------

    /// The leaves of a type under `depth` variables.
    fn leaves_at(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        if self.stack.len() >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let forced = force(ask.cx, ty.clone())?;
        // `Str` has no size of its own and is held behind a lend or a `Ptr`
        // (`lang.md` 5): bare, it is no runtime value at all.
        if is_bare_str(ask, &forced) {
            return Err(NoLayout::BareStr.into());
        }
        if self.declared_of(&forced).is_none()
            && no_size(ask.cx, ask.levels, depth, &forced, &[], &[])?.is_yes()
        {
            return Ok(Vec::new());
        }
        if let Some(why) = stuck(ask, depth, &forced)? {
            return Err(why.into());
        }
        let key = self.key_of(ask, depth, &forced)?;
        if let Some(found) = self.leaves.get(&key) {
            return Ok(found.clone());
        }
        if let Some(why) = self.refused.get(&key) {
            return Err(why.clone().into());
        }
        let outermost = self.stack.is_empty();
        let result = self.compute_leaves(ask, depth, &forced, key);
        match &result {
            Ok(found) => {
                self.leaves.insert(key, found.clone());
            }
            // A refusal found inside another type may name that type, so
            // only the answer asked from outside is kept.
            Err(LeafError::NoLayout(why)) if outermost => {
                self.refused.insert(key, why.clone());
            }
            Err(_) => {}
        }
        result
    }

    /// The leaves of a forced type with a size that no table holds yet.
    fn compute_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        forced: &Value,
        key: TypeKey,
    ) -> Result<Vec<Ty>, LeafError> {
        match self.shape(ask, depth, forced)? {
            Shape::Scalar(ty) => Ok(vec![ty]),
            Shape::Empty => Ok(Vec::new()),
            Shape::Array { of, length } => {
                self.stack.push(Stacked {
                    former: None,
                    key,
                    args: Vec::new(),
                });
                let found = self.array_leaves(ask, depth, &of, &length);
                self.stack.pop();
                found
            }
            // The same value, so the same leaves.
            Shape::Unaligned { of } => {
                self.stack.push(Stacked {
                    former: None,
                    key,
                    args: Vec::new(),
                });
                let found = self.leaves_at(ask, depth, &of);
                self.stack.pop();
                found
            }
            Shape::Record {
                former,
                args,
                fields,
            } => {
                self.enter(ask, former, key, args)?;
                let found = self.fields_leaves(ask, depth, &fields);
                self.stack.pop();
                found
            }
            Shape::Variant {
                former,
                args,
                ctors,
            } => {
                self.enter(ask, Some(former), key, args)?;
                let found = self.ctors_leaves(ask, depth, ctors);
                self.stack.pop();
                let id = self.make_variant(ask, former, found?)?;
                Ok(vec![Ty::Variant(id)])
            }
        }
    }

    /// The leaves of `[T; n]`: those of `T` once for each element, as a
    /// struct that holds the array lists them in the runtime IR. An element
    /// with no leaf gives none whatever the length, since the array then has
    /// no size (`lang.md` 3.3); otherwise the length has to be closed, and a
    /// list longer than [`MOST_LEAVES`] is past what the compiler holds as
    /// values.
    fn array_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        of: &Value,
        length: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        let one = self.leaves_at(ask, depth, of)?;
        if one.is_empty() {
            return Ok(Vec::new());
        }
        let count = count_of(ask, depth, length)?;
        let total = u64::try_from(one.len())
            .ok()
            .and_then(|width| width.checked_mul(count))
            .filter(|total| *total <= MOST_LEAVES)
            .ok_or(LeafError::TooDeep)?;
        let mut leaves = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
        for _ in 0..count {
            leaves.extend_from_slice(&one);
        }
        Ok(leaves)
    }

    /// The leaves of every field that exists, in order.
    fn fields_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        fields: &[Field],
    ) -> Result<Vec<Ty>, LeafError> {
        let under = above(fields, depth);
        let mut leaves = Vec::new();
        for field in fields.iter().filter(|field| field.presence.exists()) {
            leaves.extend(self.leaves_at(ask, under, &field.ty)?);
        }
        Ok(leaves)
    }

    /// The leaves of each constructor's fields that exist.
    fn ctors_leaves(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        ctors: Vec<(CtorId, Vec<Field>)>,
    ) -> Result<Vec<(CtorId, Vec<Ty>)>, LeafError> {
        let mut found = Vec::with_capacity(ctors.len());
        for (ctor, fields) in ctors {
            found.push((ctor, self.fields_leaves(ask, depth, &fields)?));
        }
        Ok(found)
    }

    /// Puts a record or a variant on the stack of types being laid out, or
    /// says that it holds itself (`lang.md` 5): the same type met again, or
    /// its former met again at `Type` arguments that are larger than the
    /// earlier ones.
    fn enter(
        &mut self,
        ask: &Ask<'_>,
        former: Option<TypeConId>,
        key: TypeKey,
        args: Vec<Option<TypeKey>>,
    ) -> Result<(), LeafError> {
        if let Some(former) = former {
            for stacked in self.stack.iter().filter(|one| one.former == Some(former)) {
                if stacked.key == key || self.keys.larger(ask.cx, &args, &stacked.args)? {
                    return Err(NoLayout::HoldsItself(former).into());
                }
            }
        }
        self.stack.push(Stacked { former, key, args });
        Ok(())
    }

    // ---- layout ------------------------------------------------------------

    /// What a place in memory of a type under `depth` variables holds. It is
    /// read from the shape of the type and not from its leaves, so that an
    /// array of any length has a layout, even one too long to be a value.
    fn lay_at(&mut self, ask: &mut Ask<'_>, depth: Lvl, ty: &Value) -> Result<Lay, LeafError> {
        if self.stack.len() >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let forced = force(ask.cx, ty.clone())?;
        if is_bare_str(ask, &forced) {
            return Err(NoLayout::BareStr.into());
        }
        if self.declared_of(&forced).is_none()
            && no_size(ask.cx, ask.levels, depth, &forced, &[], &[])?.is_yes()
        {
            return Err(NoLayout::NoSize.into());
        }
        if let Some(why) = stuck(ask, depth, &forced)? {
            return Err(why.into());
        }
        let key = self.key_of(ask, depth, &forced)?;
        if let Some(lay) = self.lays.get(&key) {
            return Ok(lay.clone());
        }
        if let Some(why) = self.refused.get(&key) {
            return Err(why.clone().into());
        }
        let outermost = self.stack.is_empty();
        let result = self.compute_lay(ask, depth, &forced, key);
        match &result {
            Ok(lay) => {
                self.lays.insert(key, lay.clone());
            }
            // As for the leaves, only the answer asked from outside is kept.
            Err(LeafError::NoLayout(why)) if outermost => {
                self.refused.insert(key, why.clone());
            }
            Err(_) => {}
        }
        result
    }

    /// What a place in memory of a forced type with a size holds, when no
    /// table holds it yet.
    fn compute_lay(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        forced: &Value,
        key: TypeKey,
    ) -> Result<Lay, LeafError> {
        match self.shape(ask, depth, forced)? {
            Shape::Scalar(ty) => Ok(Lay::Leaf(ty)),
            Shape::Empty => Err(NoLayout::NoSize.into()),
            Shape::Array { of, length } => {
                self.stack.push(Stacked {
                    former: None,
                    key,
                    args: Vec::new(),
                });
                let found = self.array_lay(ask, depth, &of, &length);
                self.stack.pop();
                found
            }
            Shape::Unaligned { of } => {
                self.stack.push(Stacked {
                    former: None,
                    key,
                    args: Vec::new(),
                });
                let found = self.lay_at(ask, depth, &of);
                self.stack.pop();
                found.map(Lay::unaligned)
            }
            // A variant is one leaf, which its leaves make.
            Shape::Variant { .. } => match self.leaves_at(ask, depth, forced)?.as_slice() {
                [one] => Ok(Lay::Leaf(*one)),
                _ => Err(LeafError::Internal("a variant is not one leaf")),
            },
            Shape::Record {
                former,
                args,
                fields,
            } => {
                self.enter(ask, former, key, args)?;
                let members = self.members(ask, depth, &fields);
                self.stack.pop();
                let lays: Vec<Lay> = members?.into_iter().flatten().collect();
                match lays.as_slice() {
                    [] => Err(NoLayout::NoSize.into()),
                    // A record of one leaf is that leaf: it needs no struct,
                    // and its one field is at the address of the record.
                    [Lay::Leaf(one)] => Ok(Lay::Leaf(*one)),
                    _ => self.make_struct(ask, former, lays),
                }
            }
        }
    }

    /// `[T; n]` in memory: `n` times what `T` holds (`lang.md` 5). An
    /// element with no size makes an array with none, whatever the length;
    /// otherwise the length has to be closed (`lang.md` 2.10).
    fn array_lay(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        of: &Value,
        length: &Value,
    ) -> Result<Lay, LeafError> {
        let element = self.lay_at(ask, depth, of)?;
        let count = count_of(ask, depth, length)?;
        Ok(Lay::array(element, count))
    }

    /// What each field of a record holds in memory, `None` for a field that
    /// takes no part in its struct: one that does not exist, or one that
    /// exists and still has no size, a lend of a token.
    fn members(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        fields: &[Field],
    ) -> Result<Vec<Option<Lay>>, LeafError> {
        let under = above(fields, depth);
        let mut members = Vec::with_capacity(fields.len());
        for field in fields {
            if !field.presence.exists() {
                members.push(None);
                continue;
            }
            members.push(match self.lay_at(ask, under, &field.ty) {
                Ok(lay) => Some(lay),
                Err(LeafError::NoLayout(NoLayout::NoSize)) => None,
                Err(error) => return Err(error),
            });
        }
        Ok(members)
    }

    /// The struct of a record from what its fields hold, made the first time
    /// a record of this former with these fields is laid out.
    fn make_struct(
        &mut self,
        ask: &Ask<'_>,
        former: Option<TypeConId>,
        lays: Vec<Lay>,
    ) -> Result<Lay, LeafError> {
        let entry = (former, lays);
        if let Some(id) = self.structs.get(&entry) {
            return Ok(Lay::Struct(*id));
        }
        let base = match former {
            Some(id) => rewrite(&former_text(ask, id)?),
            None => "tuple".to_string(),
        };
        let name = self.free_name(&base);
        let id = self.builder.struct_layout(&name, &entry.1)?;
        self.structs.insert(entry, id);
        Ok(Lay::Struct(id))
    }

    // ---- the shape of a type -------------------------------------------------

    /// What a forced type with a size is made of. A stuck type was refused
    /// before this is asked.
    fn shape(&mut self, ask: &mut Ask<'_>, depth: Lvl, forced: &Value) -> Result<Shape, LeafError> {
        match forced {
            Value::Rigid(Head::Global(id), spine) => {
                match self.declared_of(forced) {
                    // `Thread(R)` is one word whatever `R` is: the address
                    // of the block of the thread (`lang.md` 5).
                    Some(Declared::Thread) => return Ok(Shape::Scalar(Ty::Ptr)),
                    Some(Declared::Integer(_, ty)) => return Ok(Shape::Scalar(ty)),
                    Some(Declared::IntegerOf) => {
                        let (_, ty) = integer_of_keys(ask, spine)?;
                        return Ok(Shape::Scalar(ty));
                    }
                    Some(Declared::Byte) => return Ok(Shape::Scalar(Ty::Byte)),
                    Some(Declared::Unaligned) => {
                        let of = match spine.as_slice() {
                            [Elim::App(args)] => args.first().cloned(),
                            _ => None,
                        };
                        return match of {
                            Some(of) => Ok(Shape::Unaligned { of }),
                            None => Err(LeafError::Internal(
                                "`Unaligned` stands as a type with no type under it",
                            )),
                        };
                    }
                    None => {}
                }
                let builtins = *ask.cx.signature().builtins();
                if builtins.u64_type == Some(*id) && spine.is_empty() {
                    return Ok(Shape::Scalar(Ty::I64));
                }
                // `Ptr(T, id, whole)` is one word whatever `T` is, so `T` is
                // not looked into, and a record may hold the address of its
                // own type. The allocation it carries is erased (`lang.md`
                // 2.10), so no argument is read at all.
                if builtins.ptr == Some(*id)
                    && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                {
                    return Ok(Shape::Scalar(Ty::Ptr));
                }
                // `Ref(T)` is one word whatever `T` is, the address of a cell
                // (`lang.md` 5): `T` is not looked into, so a record may hold
                // the address of its own type, and `Ref(Str)` has a layout.
                if builtins.ref_type == Some(*id)
                    && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                {
                    return Ok(Shape::Scalar(Ty::Ptr));
                }
                let decl = ask.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.kind == GlobalKind::Extern {
                    return Err(NoLayout::UnknownExtern(*id).into());
                }
                Err(LeafError::Internal("a global with a size stands as a type"))
            }
            Value::Pi(_, _) => Ok(Shape::Scalar(Ty::Code)),
            Value::Array(parts) => Ok(Shape::Array {
                of: parts.0.clone(),
                length: parts.1.clone(),
            }),
            // A lend is the address of the cell it lends, whatever that cell
            // holds, and nothing when it lends a token (`lang.md` 4.6). `Str`
            // is the one type with no size of its own whose bytes a lend
            // holds (`lang.md` 5).
            Value::Lent(_, parts) => {
                let lent = force(ask.cx, parts.0.clone())?;
                if is_bare_str(ask, &lent)
                    || !no_size(ask.cx, ask.levels, depth, &lent, &[], &[])?.is_yes()
                {
                    Ok(Shape::Scalar(Ty::Ptr))
                } else {
                    Ok(Shape::Empty)
                }
            }
            Value::TupleTy(closure, _) => {
                let fields = open_fields(
                    ask.cx,
                    ask.levels,
                    closure.telescope,
                    closure.env.clone(),
                    depth,
                )?;
                check_type_fields(ask, &fields, depth)?;
                Ok(Shape::Record {
                    former: None,
                    args: Vec::new(),
                    fields,
                })
            }
            Value::TypeCon(id, args) => self.inductive(ask, depth, *id, args),
            _ => Err(LeafError::Internal(
                "a value that is no type stands as a type",
            )),
        }
    }

    /// The shape of a `type` applied to its parameters and its indices.
    fn inductive(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        id: TypeConId,
        args: &[Value],
    ) -> Result<Shape, LeafError> {
        let decl = ask.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let (params_id, indices, ctors) = (decl.params, decl.indices, decl.ctors.clone());
        let store = ask.cx.store();
        let params = store.telescope_len(params_id) as usize;
        if args.len() != params.saturating_add(store.telescope_len(indices) as usize) {
            return Err(LeafError::Internal(
                "a type former that is not given every argument",
            ));
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
        let type_args = self.type_args(ask, depth, params_id, &given)?;
        let under_params = Env::empty().extend(given);
        let mut opened = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let fields = ask
                .cx
                .signature()
                .ctor(ctor)
                .ok_or(CoreError::BadId)?
                .fields;
            let fields = open_fields(ask.cx, ask.levels, fields, under_params.clone(), depth)?;
            check_type_fields(ask, &fields, depth)?;
            opened.push((ctor, fields));
        }
        if opened.len() >= 2 {
            return Ok(Shape::Variant {
                former: id,
                args: type_args,
                ctors: opened,
            });
        }
        match opened.pop() {
            Some((_, fields)) => Ok(Shape::Record {
                former: Some(id),
                args: type_args,
                fields,
            }),
            // A type with no constructor has no size, and was answered before.
            None => Err(LeafError::Internal(
                "a type with no constructor was asked for its layout",
            )),
        }
    }

    /// The key of each parameter of a former that is a `Type` or a family,
    /// and `None` at every other: what "a larger type" is read on.
    fn type_args(
        &mut self,
        ask: &mut Ask<'_>,
        depth: Lvl,
        params: lus_core::ids::TelescopeId,
        given: &[Value],
    ) -> Result<Vec<Option<TypeKey>>, LeafError> {
        let binders: Vec<Binder> = ask
            .cx
            .store()
            .telescope(params)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = Env::empty();
        let mut out = Vec::with_capacity(binders.len());
        for (binder, arg) in binders.iter().zip(given.iter()) {
            let ty = eval(ask.cx, &env, binder.ty)?;
            out.push(if is_type_or_family(ask.cx, depth, &ty)? {
                Some(self.key_of(ask, depth, arg)?)
            } else {
                None
            });
            env = env.push(arg.clone());
        }
        Ok(out)
    }

    // ---- variants and names --------------------------------------------------

    /// The variant of a type of two constructors or more, made the first time
    /// a type of this former with these leaves is asked for.
    fn make_variant(
        &mut self,
        ask: &mut Ask<'_>,
        former: TypeConId,
        ctors: Vec<(CtorId, Vec<Ty>)>,
    ) -> Result<VariantId, LeafError> {
        let entry = (former, ctors);
        if let Some(id) = self.variants.get(&entry) {
            return Ok(*id);
        }
        let mut defs: Vec<CtorDef> = Vec::with_capacity(entry.1.len());
        for (ctor, fields) in &entry.1 {
            let decl = ask.cx.signature().ctor(*ctor).ok_or(CoreError::BadId)?;
            let base = rewrite(&(ask.names)(decl.name));
            let mut name = base.clone();
            let mut number = 0u32;
            while defs.iter().any(|def| def.name == name) {
                number = number.saturating_add(1);
                name = format!("{base}_{number}");
            }
            defs.push(CtorDef {
                name,
                fields: fields.clone(),
            });
        }
        let mut base = rewrite(&former_text(ask, former)?);
        for (_, fields) in &entry.1 {
            for leaf in fields {
                base.push('_');
                base.push_str(&self.leaf_text(*leaf));
            }
        }
        let name = self.free_name(&base);
        let id = self.builder.variant(&name, defs)?;
        self.variants.insert(entry, id);
        Ok(id)
    }

    /// How a leaf is written in the name of a variant: as the text form
    /// writes its type.
    fn leaf_text(&self, leaf: Ty) -> String {
        match leaf {
            Ty::I64 => "i64".to_string(),
            Ty::I8 => "i8".to_string(),
            Ty::I16 => "i16".to_string(),
            Ty::I32 => "i32".to_string(),
            Ty::Byte => "byte".to_string(),
            Ty::Ptr => "ptr".to_string(),
            Ty::Code => "code".to_string(),
            Ty::Variant(id) => self
                .builder
                .program()
                .variant(id)
                .map_or_else(|| "variant".to_string(), |def| def.name.clone()),
        }
    }

    /// `base` when no variant or struct has it, and `base_1`, `base_2`, and
    /// so on when one does: the two share one namespace in the text form.
    fn free_name(&self, base: &str) -> String {
        let mut name = base.to_string();
        let mut number = 0u32;
        while self.type_name_taken(&name) {
            number = number.saturating_add(1);
            name = format!("{base}_{number}");
        }
        name
    }

    /// True when a variant or a struct of the program has this name.
    fn type_name_taken(&self, name: &str) -> bool {
        let program = self.builder.program();
        program.variants.iter().any(|variant| variant.name == name)
            || program.layouts.iter().any(|layout| layout.name == name)
    }

    /// The key of a type under `depth` variables, the variables folded.
    fn key_of(&mut self, ask: &mut Ask<'_>, depth: Lvl, ty: &Value) -> Result<TypeKey, LeafError> {
        match self.keys.key(ask.cx, ask.levels, depth, ty) {
            Ok(key) => Ok(key),
            Err(CoreError::Malformed) => Err(LeafError::Internal(
                "a type with an unknown or a variable past its scope",
            )),
            Err(error) => Err(error.into()),
        }
    }
}

/// What a closed value of `Sign` or of `Width` of `machine.lus` says: its
/// constructor, read by its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntegerKey {
    /// `.Unsigned` or `.Signed`: true for the signed one.
    Sign(bool),
    /// `.W8`, `.W16`, `.W32` or `.W64`: the runtime type of that width.
    Width(Ty),
}

/// The key a value is, when it is a constructor of `Sign` or of `Width`
/// with no field. `None` for anything else, a key that is not closed too.
pub fn integer_key(
    cx: &mut Cx,
    names: &dyn Fn(Name) -> String,
    value: &Value,
) -> Result<Option<IntegerKey>, CoreError> {
    let Value::Ctor(ctor, fields) = force(cx, value.clone())? else {
        return Ok(None);
    };
    if !fields.is_empty() {
        return Ok(None);
    }
    let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    Ok(match names(decl.name).as_str() {
        "Unsigned" => Some(IntegerKey::Sign(false)),
        "Signed" => Some(IntegerKey::Sign(true)),
        "W8" => Some(IntegerKey::Width(Ty::I8)),
        "W16" => Some(IntegerKey::Width(Ty::I16)),
        "W32" => Some(IntegerKey::Width(Ty::I32)),
        "W64" => Some(IntegerKey::Width(Ty::I64)),
        _ => None,
    })
}

/// The sign and the width `Integer` of `machine.lus` is applied to: one
/// `Sign` and one `Width`, each closed, since a layout is asked at an
/// instance and both are keys there (`lang.md` 2.15 and 5).
fn integer_of_keys(ask: &mut Ask<'_>, spine: &[Elim]) -> Result<(bool, Ty), LeafError> {
    let mut sign = None;
    let mut width = None;
    let mut count = 0usize;
    for elim in spine {
        let Elim::App(args) = elim else {
            return Err(LeafError::Internal(
                "an integer type is taken apart where a type stands",
            ));
        };
        for arg in args.iter() {
            count = count.saturating_add(1);
            match integer_key(ask.cx, ask.names, arg)? {
                Some(IntegerKey::Sign(signed)) => sign = Some(signed),
                Some(IntegerKey::Width(ty)) => width = Some(ty),
                None => {}
            }
        }
    }
    match (sign, width, count) {
        (Some(signed), Some(ty), 2) => Ok((signed, ty)),
        _ => Err(LeafError::Internal(
            "an integer type whose sign and width are not closed at its instance",
        )),
    }
}

/// The depth above every field of a telescope that [`open_fields`] opened
/// at `depth`: where their types are asked.
fn above(fields: &[Field], depth: Lvl) -> Lvl {
    fields
        .last()
        .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)))
}

/// Refuses a runtime field whose type mentions a field of the same
/// telescope that is a `Type` or a family (`lang.md` 5): what it holds would
/// depend on a type that is not there. A `Type` field no runtime field
/// mentions changes nothing about the bytes.
fn check_type_fields(ask: &mut Ask<'_>, fields: &[Field], depth: Lvl) -> Result<(), LeafError> {
    let binders: Vec<Lvl> = fields
        .iter()
        .filter(|field| field.binds_type)
        .map(|field| field.level)
        .collect();
    if binders.is_empty() {
        return Ok(());
    }
    let under = above(fields, depth);
    for field in fields
        .iter()
        .filter(|field| field.presence == Presence::Leaves)
    {
        let term = quote(ask.cx, under, &field.ty, QuoteMode::Folded)?;
        let mentioned = free_levels(ask.cx, term, under)?;
        if mentioned.iter().any(|level| binders.contains(level)) {
            return Err(NoLayout::TypeInAField.into());
        }
    }
    Ok(())
}

/// Why a forced type is stuck and has no layout, or `None` when it is not
/// stuck (`lang.md` 5). A type is stuck when a `match` or a field waits on a
/// value, when it is a call of a definition that does not reduce, or when it
/// is a variable: the variable of a field that binds a `Type`.
fn stuck(ask: &mut Ask<'_>, depth: Lvl, forced: &Value) -> Result<Option<NoLayout>, LeafError> {
    let Value::Rigid(head, spine) = forced else {
        if let Value::Flex(..) = forced {
            return Err(LeafError::Internal("an unknown is left in a type"));
        }
        return Ok(None);
    };
    let waits = spine
        .iter()
        .any(|elim| matches!(elim, Elim::Match(..) | Elim::Proj(..)));
    let stuck = match head {
        // A bare variable in a type stands for a `Type` a field binds.
        Head::Var(_) if spine.is_empty() => return Ok(Some(NoLayout::TypeInAField)),
        // A memory operation that erased evaluation leaves as it is, the
        // content `p.val` of a cell, is an erased value like a variable, and a
        // type that waits on one is stuck on it (`lang.md` 2.10). So is what
        // a binding of a call that is no term names: a new value that never
        // unfolds (rule 6 of `lang.md` 1.3).
        // And so is a built-in form of memory: an address, a part and a
        // token are values no layout reads.
        Head::Var(_)
        | Head::Fix(..)
        | Head::Decided(_)
        | Head::Memory(_)
        | Head::Bound(..)
        | Head::Form(_) => true,
        Head::Global(id) => {
            let decl = ask.cx.signature().global(*id).ok_or(CoreError::BadId)?;
            waits || decl.kind == GlobalKind::Def
        }
    };
    if !stuck {
        return Ok(None);
    }
    let term = quote(ask.cx, depth, forced, QuoteMode::Folded)?;
    Ok(Some(NoLayout::StuckOnErased(term)))
}

/// The number of each field among the fields that take part in the struct,
/// `None` for a field that does not.
fn numbered(members: &[Option<Lay>]) -> Vec<Option<u32>> {
    let mut next = 0u32;
    members
        .iter()
        .map(|member| {
            member.is_some().then(|| {
                let number = next;
                next = next.saturating_add(1);
                number
            })
        })
        .collect()
}

/// Whether a forced type is `Str` itself, not behind a lend or a `Ptr`.
fn is_bare_str(ask: &Ask<'_>, forced: &Value) -> bool {
    let builtins = ask.cx.signature().builtins();
    matches!(forced, Value::Rigid(Head::Global(id), spine)
        if spine.is_empty() && builtins.str_type == Some(*id))
}

/// The length of an array as a count, when it is closed: a `Nat` literal, or
/// `succ` and `zero` around one. A length that runs has no layout, and the
/// answer names the length as it was written: "`[u64; nat(count)]` has no
/// layout here: `count` runs" (`lang.md` 2.10). A length past 64 bits is past
/// what any machine holds.
fn count_of(ask: &mut Ask<'_>, depth: Lvl, length: &Value) -> Result<u64, LeafError> {
    let builtins = *ask.cx.signature().builtins();
    let mut current = force(ask.cx, length.clone())?;
    let mut layers = 0u64;
    for _ in 0..MAX_DEPTH {
        match current {
            Value::Nat(number) => {
                return u64::try_from(&number)
                    .ok()
                    .and_then(|base| base.checked_add(layers))
                    .ok_or(LeafError::TooDeep);
            }
            Value::Ctor(id, args) if builtins.zero == Some(id) && args.is_empty() => {
                return Ok(layers);
            }
            Value::Ctor(id, args) if builtins.succ == Some(id) && args.len() == 1 => {
                let pred = args.first().cloned().ok_or(CoreError::Malformed)?;
                layers = layers.checked_add(1).ok_or(LeafError::TooDeep)?;
                current = force(ask.cx, pred)?;
            }
            _ => {
                let term = quote(ask.cx, depth, length, QuoteMode::Folded)?;
                return Err(NoLayout::LengthRuns(term).into());
            }
        }
    }
    Err(LeafError::TooDeep)
}

/// The name of a type former as declared.
fn former_text(ask: &Ask<'_>, id: TypeConId) -> Result<String, LeafError> {
    let decl = ask.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    Ok((ask.names)(decl.name))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_taken_name_gets_a_number() {
        let mut leaves = Leaves::new();
        let first = leaves.free_name("Option_i64");
        assert_eq!(first, "Option_i64");
        let made = leaves.builder_mut().struct_layout(&first, &[]);
        assert!(made.is_ok());
        let second = leaves.free_name("Option_i64");
        assert_eq!(second, "Option_i64_1");
        let made = leaves.builder_mut().struct_layout(&second, &[]);
        assert!(made.is_ok());
        assert_eq!(leaves.free_name("Option_i64"), "Option_i64_2");
    }

    #[test]
    fn only_a_defect_is_internal() {
        assert!(!LeafError::NoLayout(NoLayout::NoSize).is_internal());
        assert!(!LeafError::TooDeep.is_internal());
        assert!(LeafError::Core(CoreError::BadId).is_internal());
        assert!(LeafError::Internal("test").is_internal());
        assert_eq!(LeafError::from(CoreError::TooDeep), LeafError::TooDeep);
    }

    #[test]
    fn fields_are_numbered_among_those_that_take_part_in_the_struct() {
        let word = Some(Lay::Leaf(Ty::I64));
        let words = Some(Lay::array(Lay::Leaf(Ty::I64), 3));
        let members = [word.clone(), None, words, None, word];
        assert_eq!(
            numbered(&members),
            vec![Some(0), None, Some(1), None, Some(2)]
        );
    }

    #[test]
    fn the_depth_above_the_fields_is_past_the_last() {
        let field = |level| Field {
            ty: Value::U64(0),
            mark: lus_core::ids::Mark::Many,
            level: Lvl(level),
            presence: Presence::Leaves,
            binds_type: false,
        };
        assert_eq!(above(&[], Lvl(3)), Lvl(3));
        assert_eq!(above(&[field(4), field(5)], Lvl(3)), Lvl(6));
    }
}
