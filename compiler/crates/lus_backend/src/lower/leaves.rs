//! Leaves and layout of a type at an instance: the runtime types a value of
//! it is made of, and how it sits in memory as a C struct (`lang.md` 5). This
//! is where the variant of a type of two constructors or more and the struct
//! of a record are made, and where a type with no layout is found (LUS6002).
//!
//! **What exists.** A field of a constructor or of a tuple type exists by the
//! rule of erasure (`erase.rs`, [`open_fields`]): its mark is `linear` or `free`, its
//! type is not `Type` or a family, and its type has a size (`lang.md` 3.3),
//! judged with the parameters of the type given and the fields before it as
//! variables. Only a field that exists has leaves; the others are gone at
//! runtime (`lang.md` 5: a field held at `ghost` or `tracked` and a field of no
//! size have no representation). So a tuple of an address and its two
//! tokens is the address. A field of no size whose layout is aligned above
//! a byte, an array of no element, still aligns the record it is in: in
//! memory it is an array of no element at that alignment, and it holds no
//! leaf.
//!
//! **The tag.** A type of two constructors or more that has a size and
//! needs a tag is a variant, whatever its fields: `Option` of a token is
//! used once and needs a tag to tell `.None` from `.Some`, so it is in the
//! program and is one leaf, a variant none of whose constructors holds a
//! leaf (`lang.md` 3.3 and rule 2 of 1.3). The same type in a binder held `tracked` is never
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
//! behind a `Pointer`, or its former met again at `Type` arguments that are
//! larger, as `types.rs` reads it. A `Natural` index that shrinks and ends is not
//! larger, so `Down(k)` is laid out.
//!
//! **Memory types** (`lang.md` 2.10 and 5). A `Pointer(T)` is one address
//! whatever `T` is. `Text` has no size of its own, so `Pointer(Text)` is one
//! address and `Text` bare has no layout. `Array(T, n)` is `n` times `T` in
//! memory, and its leaves are those of `T` once per element, up to what the
//! runtime IR lists (`rir::MOST_LEAVES`); as a value its `n` has to be
//! closed, or the array has no layout. The layout of a type is read from
//! its shape, so an array too long to be a value still has one.
//!
//! **Held arrays** (`lang.md` 5). An array whose leaves would be more than
//! the runtime IR lists is held in memory: as a value it is one leaf, the
//! address of a block of the frame that holds it, and [`Leaves::held_leaves`]
//! says which leaves are such addresses. A record may hold one, since its
//! fields are its leaves in a row, up to what a value lists: a record of
//! more is held whole, one address of a block laid out as its struct. A
//! type of two constructors or more one of which holds one is held whole:
//! its value is one address too, of a block that holds its tag and the
//! fields of its constructor as the layout says. So is a type of several
//! constructors that needs no tag (`lang.md` 3.3): its bytes tell no
//! constructor, so a value of it moves as its bytes alone, and its block
//! holds the fields of its constructor at offset 0 and no tag. The place in
//! memory of either is a variant of its own, made from every leaf of each
//! constructor in memory, the arrays unrolled, which no value holds in
//! registers ([`MemoryVariant`]).
//!
//! **Declared types** (`lang.md` 2.2 and 5). A declared type of class `free` or
//! `linear` has the layout the backend's table gives it. `Pointer`, `Array` and
//! `Text` are the ones the checker knows by name. The table here has the
//! others, each found by the builtins: `FixedInteger(sign, width)` of
//! `fixed_integers.lus` has its width, and its two arguments are closed at an
//! instance (`lang.md` 2.11 and 2.15); `u8` to `i64` are definitions that
//! unfold to it. `Byte` of `bytes.lus` is one byte of memory, `Unaligned(T)`
//! of the same file the layout of `T` at alignment 1, with the leaves of
//! `T`, and `Thread(R)` of `threads.lus` one word. A runtime type has a
//! width and no sign, so `u8` and `i8` are one leaf: the sign is in the
//! instruction. The table answers before the rules of size are asked, since
//! it is what gives a declared type its size.
//!
//! **One walk.** The leaves of a type, its layout and what each leaf is as
//! an address are three answers of one walk over the type ([`Leaves::walk`]),
//! which decides once which shapes have no layout. Each answer says only
//! what a shape gives. Each is asked apart, since a struct is made only for
//! a type whose layout is asked.
//!
//! **Keys.** Every type is asked in the context of its scope, and its key
//! folds the variables of that scope (`types.rs`): the leaves of a type do
//! not depend on an erased value, so the type of a field that mentions an
//! earlier field is answered and kept like any other.
//!
//! **Variants and structs** are kept by what they are made of: a variant by
//! its former and the leaves of each constructor, with the layout of each
//! field where one is a struct, an array or at alignment 1, since memory
//! lays a constructor out as a struct of its fields (`lang.md` 5). So
//! `Decision(Equal(u64, 1, 2))` and `Decision(Equal(u64, 3, 4))` are one variant. A struct
//! is kept by its former, or `tuple`, and the layout of each field. A
//! variant is named after its former when no constructor holds a leaf
//! (`Decision`), and after its former and its leaves otherwise (`Option_i64`); a
//! struct after its former. The names go
//! through the rewriting of `names.rs`, and a name that is taken gets `_1`,
//! `_2`, and so on until it is free.

//!
//! **The kernel decides.** Whether a type has no size is whether its layout
//! has no byte, which the kernel reads (`lang.md` 3.3, [`size::no_byte`]);
//! the one constructor a type is laid out as, whether it needs a tag, the
//! bounds proofs give a field, and the keys of an integer, a float and a
//! vector are the kernel's answers too. This module only names what those
//! answers make in the runtime IR.

use std::collections::BTreeMap;

use lus_kernel::eval::{self, whnf};
use lus_kernel::floats::precision_of;
use lus_kernel::value::Spine;
use lus_kernel::{Refusal, Why, size};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, Name, Origin, TypeConId};
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use num_bigint::BigUint;

use super::erase::{Field, Presence, is_type_or_family, opened_ctor_fields, opened_fields};
use super::facts::{LeafFact, power_of_two};
use super::judge::{Context, Elim, Env, Judge, Telescope, Value, ValueKind};
use super::names::rewrite;
use super::types::TypeKeys;
use super::{LowerError, NoLayout, TypeKey};
use crate::layout::{LayoutError, Target, lay_alone};
use crate::rir::build::{BuildError, Builder};
use crate::rir::{CtorDef, Lay, LayoutId, MOST_LEAVES, Ty, VariantId, VectorTy};

/// How many types may be nested inside one another, by value, while the
/// leaves of one are computed. A type whose former comes back at a larger
/// type is refused before this; the bound catches a growth no place shows
/// alone, and keeps the walk off the end of the stack (LUS9002).
pub const MAX_NESTING: usize = crate::rir::MOST_NESTING;

/// Why a type has no leaves or no layout, or why the question could not be
/// answered.
#[derive(Clone, Debug)]
pub enum LeafError {
    /// The type has no layout, for this reason (LUS6002, `lang.md` 5): a
    /// value the reason names is kept as the kernel has it.
    NoLayout(NoLayout<Value>),
    /// Types are nested deeper than the walk goes, or a term deeper than the
    /// kernel reads: a limit of the compiler (LUS9002).
    TooDeep,
    /// The type holds more leaves than the runtime IR lists: a limit of the
    /// compiler (LUS9002).
    TooMany,
    /// The store does not hold what an id names. A checked program never
    /// gives this.
    Core(CoreError),
    /// The kernel refused to read the type. A checked program never gives
    /// this.
    Refused(Box<Refusal>),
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
        !matches!(
            self,
            LeafError::NoLayout(_) | LeafError::TooDeep | LeafError::TooMany
        )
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

impl From<Refusal> for LeafError {
    fn from(refusal: Refusal) -> Self {
        match refusal.why {
            // A limit of the kernel is a limit of the compiler (LUS9002).
            Why::Limit => LeafError::TooDeep,
            _ => LeafError::Refused(Box::new(refusal)),
        }
    }
}

impl From<LowerError> for LeafError {
    fn from(error: LowerError) -> Self {
        match error {
            LowerError::TooDeep { .. } => LeafError::TooDeep,
            LowerError::Internal { what, .. } => LeafError::Internal(what),
            _ => LeafError::Internal("the lowering refused a field of a type"),
        }
    }
}

impl From<BuildError> for LeafError {
    fn from(error: BuildError) -> Self {
        // An array nested past the one limit of nesting is a limit of the
        // compiler, as a type nested past it is (LUS9002).
        if error == BuildError::ArrayTooDeep {
            return LeafError::TooDeep;
        }
        LeafError::Build(error)
    }
}

impl From<NoLayout<Value>> for LeafError {
    fn from(why: NoLayout<Value>) -> Self {
        LeafError::NoLayout(why)
    }
}

/// A type the library declares with no definition, whose layout the
/// backend's table gives (`lang.md` 5), beside the ones the checker knows
/// for other rules. It is found by the builtins the signature holds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Declared {
    /// `Thread(R)` of `threads.lus`: one word, the address of the block that
    /// holds the state and the result of the thread.
    Thread,
    /// `FixedInteger(sign, width)` of `fixed_integers.lus`, the former of the eight
    /// integer types: its arguments say which.
    Integer,
    /// `Float(precision)` of `floats.lus`, the former of `f32` and `f64`.
    Float,
    /// `Vector(sign, width, lanes)` of `simd.lus`: lanes of one integer
    /// type side by side.
    Vector,
    /// `Byte` of `bytes.lus`: one byte of memory, a number or a piece of an
    /// address.
    Byte,
    /// `Unaligned(T)` of `bytes.lus`: `T` at alignment 1, the same bytes at
    /// any address (`lang.md` 2.10).
    Unaligned,
}

impl Declared {
    /// Every declared type of the table, each with the global the library
    /// declared it as, when it did.
    pub fn all(signature: &Signature) -> [(Declared, Option<GlobalId>); 6] {
        let builtins = signature.builtins();
        [
            (Declared::Thread, builtins.global(Known::ThreadsThread)),
            (
                Declared::Integer,
                builtins.global(Known::FixedIntegersFixedInteger),
            ),
            (Declared::Float, builtins.global(Known::FloatsFloat)),
            (Declared::Vector, builtins.global(Known::SimdVector)),
            (Declared::Byte, builtins.global(Known::PreludeByte)),
            (Declared::Unaligned, builtins.global(Known::BytesUnaligned)),
        ]
    }
}

/// The place in memory of a type of two constructors or more that is held
/// whole (`lang.md` 5), one that needs no tag or holds an array held in
/// memory: a variant whose constructors list every leaf they hold in memory.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MemoryVariant {
    /// The variant of the same constructors with no field, whose value is
    /// the tag: a load of it at the address of the block reads the tag.
    /// `None` for a type that needs no tag, whose block holds none.
    pub tag: Option<VariantId>,
    /// What each field that exists of each constructor holds in memory, in
    /// order.
    pub ctors: Vec<Vec<Lay>>,
}

/// A variant as it is kept: its former, then each constructor with its
/// leaves and, when one of its fields is a struct, an array or at
/// alignment 1, what each field holds in memory.
type VariantEntry = (TypeConId, Vec<(CtorId, Vec<Ty>, Option<Vec<Lay>>)>);

/// One constructor opened: its fields, and the context they stand in, the
/// scope of the type with every field after it.
struct Opened {
    ctor: CtorId,
    fields: Vec<Field>,
    inner: Context,
}

/// The constructors of a type of two constructors or more, each with its
/// fields, and whether the type needs a tag (`lang.md` 3.3).
struct Ctors {
    ctors: Vec<Opened>,
    tagged: bool,
}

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
    /// What each leaf of each type is as an address, once computed.
    facts: BTreeMap<TypeKey, Vec<LeafFact>>,
    /// Which leaves of each type are the address of a held array, once
    /// computed.
    held: BTreeMap<TypeKey, Vec<bool>>,
    /// How many leaves each type lists, and whether it is a record held
    /// whole, once computed.
    whole: BTreeMap<TypeKey, (u64, bool)>,
    /// Why a type has no layout, once found.
    refused: BTreeMap<TypeKey, NoLayout<Value>>,
    /// What a place in memory of each type holds.
    lays: BTreeMap<TypeKey, Lay>,
    /// For each record, the number of each field among the fields that
    /// exist.
    indices: BTreeMap<TypeKey, Vec<Option<u32>>>,
    /// Every variant made, by what it is made of.
    variants: BTreeMap<VariantEntry, VariantId>,
    /// Every variant made for a type held whole in memory, by whether it
    /// has a tag and what it is made of, and what each is.
    memory: BTreeMap<(bool, VariantEntry), VariantId>,
    in_memory: BTreeMap<VariantId, MemoryVariant>,
    /// The variant of the tag alone of each variant in registers that a
    /// `match` on an address reads (`lang.md` 2.6), once made.
    tags: BTreeMap<VariantId, VariantId>,
    /// The variant of a comparison a `match` on an address of the niche
    /// shape tests its niche with, once made.
    niche_test: Option<VariantId>,
    /// Every struct made, by what it is made of.
    structs: BTreeMap<StructEntry, LayoutId>,
    /// The records and variants whose leaves are being computed, outermost
    /// first.
    stack: Vec<Stacked>,
    /// The target the layouts are for, once known: there a layout whose
    /// size does not fit in a word is refused.
    target: Option<Target>,
}

/// A record or a variant whose leaves are being computed.
struct Stacked {
    /// Its former, or `None` for a tuple type.
    former: Option<TypeConId>,
    /// Its key, or `None` for a tuple type, which is walked again where it
    /// is met.
    key: Option<TypeKey>,
    /// The key of each parameter of its former that is a `Type` or a family,
    /// and `None` at every other parameter.
    args: Vec<Option<TypeKey>>,
}

/// What every step of the walk reads: the kernel, and the text of a name.
struct Ask<'a, 'k> {
    judge: &'a mut Judge<'k>,
    names: &'a dyn Fn(Name) -> String,
}

/// What a type is made of, read from its head.
enum Shape {
    /// One scalar, and what it is as an address.
    Scalar(Ty, LeafFact),
    /// `[T; n]`: the element type and the length, a `Natural` that has to be
    /// closed for the array to have a layout (`lang.md` 2.10).
    Array { of: Value, length: Value },
    /// `Unaligned(T)`: what `T` is made of, at alignment 1.
    Unaligned { of: Value },
    /// A tuple type, or a type of one constructor: its fields in order, the
    /// context they stand in, and the constructor, which a tuple type has
    /// none of.
    Record {
        former: Option<TypeConId>,
        args: Vec<Option<TypeKey>>,
        ctor: Option<CtorId>,
        fields: Vec<Field>,
        inner: Context,
    },
    /// A type of two constructors or more: the fields of each, and whether
    /// it needs a tag (`lang.md` 3.3).
    Variant {
        former: TypeConId,
        args: Vec<Option<TypeKey>>,
        ctors: Ctors,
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

    /// Lays types out for `target` from now on: a type whose size is `2^64`
    /// bytes or more has no layout there (`lang.md` 5).
    pub fn set_target(&mut self, target: Target) {
        self.target = Some(target);
    }

    /// Finds the declared types of the table among the externs of the
    /// signature.
    pub fn declare_types(&mut self, signature: &Signature) {
        for (declared, id) in Declared::all(signature) {
            let Some(id) = id else {
                continue;
            };
            let is_extern = signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Extern);
            if is_extern {
                self.declared.insert(id, declared);
            }
        }
    }

    /// The declared type of the table a forced type is, applied or not. The
    /// table gives its layout, so the rules of `lang.md` 3.3 are not asked
    /// about it: they give a declared type the size the table gives it.
    fn declared_of(&self, forced: &Value) -> Option<Declared> {
        match forced.kind() {
            ValueKind::Global(id, spine, ..)
                if spine.iter().all(|elim| matches!(elim, Elim::App(_))) =>
            {
                self.declared.get(id).copied()
            }
            _ => None,
        }
    }

    /// The sign and the width of a type that is one of the integer types of
    /// `fixed_integers.lus`: true for a signed one, and the runtime type of its
    /// width. `None` for any other type.
    pub fn integer_of(
        &self,
        judge: &mut Judge<'_>,
        ty: &Value,
    ) -> Result<Option<(bool, Ty)>, LeafError> {
        let forced = whnf(judge, ty)?;
        let ValueKind::Global(_, spine, ..) = forced.kind() else {
            return Ok(None);
        };
        match self.declared_of(&forced) {
            Some(Declared::Integer) => integer_of_keys(judge, spine).map(Some),
            _ => Ok(None),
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

    /// Every type laid out so far: its value, the variables of its scope
    /// folded into the placeholder of the keys, and what a place in memory of
    /// it holds.
    pub fn laid(&self) -> Vec<(Value, Lay)> {
        self.lays
            .iter()
            .filter_map(|(key, lay)| Some((self.keys.value(*key)?.clone(), lay.clone())))
            .collect()
    }

    /// The table of keys and the builder, once the walk is done.
    pub fn into_parts(self) -> (TypeKeys, Builder) {
        (self.keys, self.builder)
    }

    /// The leaves of a type that stands in `cx`: `[]` for a type with no
    /// size, one leaf for a scalar, an address, a function type or a
    /// variant, the leaves of each field that exists for a record, and those
    /// of the element once per element for an array, or one address for an
    /// array held in memory. `names` gives the text of a name.
    pub fn leaves_of(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        self.walk::<AskLeaves>(&mut ask, cx, ty)
    }

    /// What a place in memory of a type in `cx` holds: its one leaf, an
    /// array, or the struct of a record of more leaves, with nested records
    /// nested. A type with no size has none, which is `NoLayout::NoSize`, and
    /// neither has `Text` bare, `NoLayout::BareStr`.
    pub fn lay_of(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Result<Lay, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        self.walk::<AskLay>(&mut ask, cx, ty)
    }

    /// The number of field `field` of a record in `cx` among the fields that
    /// exist, which is the field of its struct that `FieldAddr` names.
    /// `None` when that field does not exist, or when the type is no
    /// record. A record of one leaf has no struct: the caller uses the base
    /// address itself for its one field that exists.
    pub fn field_index(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        record: &Value,
        field: u32,
    ) -> Result<Option<u32>, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        // A record with no layout has no struct to address into, and one with
        // no size has no field in memory.
        match self.walk::<AskLay>(&mut ask, cx, record) {
            Ok(_) => {}
            Err(LeafError::NoLayout(NoLayout::NoSize)) => return Ok(None),
            Err(error) => return Err(error),
        }
        let forced = whnf(ask.judge, record)?;
        // A tuple type has no key, as [`Leaves::walk`] says, and its table
        // is made again.
        let key = match forced.kind() {
            ValueKind::TupleTy(..) => None,
            _ => Some(self.key_of(&mut ask, cx, &forced)?),
        };
        let table = match key.and_then(|key| self.indices.get(&key)) {
            Some(table) => table.clone(),
            None => {
                let Shape::Record {
                    former,
                    args,
                    fields,
                    inner,
                    ..
                } = self.shape(&mut ask, cx, &forced)?
                else {
                    return Ok(None);
                };
                self.enter(&mut ask, former, key, args)?;
                let members = self.members::<AskLay>(&mut ask, &inner, &fields);
                self.stack.pop();
                let table = numbered(&members?);
                if let Some(key) = key {
                    self.indices.insert(key, table.clone());
                }
                table
            }
        };
        Ok(table.get(field as usize).copied().flatten())
    }

    /// Where field `field` of the constructor `ctor` sits in a place of a
    /// type of several constructors in `cx` (`lang.md` 2.10): the number of
    /// the constructor in its variant, and the number of the field among the
    /// fields of that constructor that take part in memory, `None` for one
    /// that does not. `Ok(None)` when the type is laid out as a record, as a
    /// type that only builds one constructor is (`lang.md` 5):
    /// [`Leaves::field_index`] numbers its fields.
    pub fn ctor_field_index(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
        ctor: CtorId,
        field: u32,
    ) -> Result<Option<(u32, Option<u32>)>, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        let forced = whnf(ask.judge, ty)?;
        let Shape::Variant {
            former,
            args,
            ctors,
        } = self.shape(&mut ask, cx, &forced)?
        else {
            return Ok(None);
        };
        // The variant of the type is made by its layout.
        self.walk::<AskLay>(&mut ask, cx, ty)?;
        let key = self.key_of(&mut ask, cx, &forced)?;
        let (number, opened) = ctors
            .ctors
            .into_iter()
            .enumerate()
            .find(|(_, one)| one.ctor == ctor)
            .ok_or(LeafError::Internal("a constructor of another type"))?;
        self.enter(&mut ask, Some(former), Some(key), args)?;
        let members = self.members::<AskLay>(&mut ask, &opened.inner, &opened.fields);
        self.stack.pop();
        let table = numbered(&members?);
        let number = u32::try_from(number)
            .map_err(|_| LeafError::Internal("a constructor past what a variant numbers"))?;
        Ok(Some((number, table.get(field as usize).copied().flatten())))
    }

    /// The variant a load of which at the address of a place of the variant
    /// `id` reads the word at its start and nothing else, which tells the
    /// constructor (`lang.md` 5): a switch on it is a switch on `id`. A
    /// variant none of whose constructors holds a leaf is that word, and so
    /// is a niche, whose one address is null for the constructor that holds
    /// nothing. A variant held whole has its tag made beside it, and one with
    /// no tag has none. Any other tagged variant gets a variant of the same
    /// constructors with no field, made the first time it is asked for.
    pub fn tag_variant(&mut self, id: VariantId) -> Result<Option<VariantId>, LeafError> {
        if let Some(found) = self.in_memory.get(&id) {
            return Ok(found.tag);
        }
        if let Some(found) = self.tags.get(&id) {
            return Ok(Some(*found));
        }
        let def = self
            .builder
            .program()
            .variant(id)
            .cloned()
            .ok_or(LeafError::Internal("a variant the program does not hold"))?;
        if def.niche().is_some() || def.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
            return Ok(Some(id));
        }
        let tags = def
            .ctors
            .iter()
            .map(|ctor| CtorDef {
                name: ctor.name.clone(),
                fields: Vec::new(),
                memory: None,
            })
            .collect();
        let name = self.free_name(&format!("{}_tag", def.name));
        // The tag of the variant has its width, so a load of this one reads
        // all of it and nothing more.
        let tag = self.declare_variant(&name, tags, def.tagged)?;
        self.tags.insert(id, tag);
        Ok(Some(tag))
    }

    /// The variant a comparison of the niche of a type of the niche shape
    /// gives (`lang.md` 5): `equal` where the niche holds the value, then
    /// `differ`, made the first time it is asked for.
    pub fn niche_test(&mut self) -> Result<VariantId, LeafError> {
        if let Some(found) = self.niche_test {
            return Ok(found);
        }
        let ctors = ["equal", "differ"]
            .map(|name| CtorDef {
                name: name.to_string(),
                fields: Vec::new(),
                memory: None,
            })
            .to_vec();
        let name = self.free_name("niche_test");
        let found = self.builder.variant(&name, ctors)?;
        self.niche_test = Some(found);
        Ok(found)
    }

    /// What each leaf of a type in `cx` is as an address (`lang.md` 2.10): a
    /// `Pointer` is one, and every other leaf is nothing. There is one entry
    /// for each of [`Leaves::leaves_of`]. A leaf inside a variant is
    /// nothing: which constructor holds it is known only at runtime.
    pub fn leaf_facts(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Result<Vec<LeafFact>, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        // The leaves first: they make the variants the type holds, which the
        // facts do not look into.
        self.walk::<AskLeaves>(&mut ask, cx, ty)?;
        self.walk::<AskFacts>(&mut ask, cx, ty)
    }

    /// Which leaves of a type in `cx` are the address of an array held in
    /// memory (`lang.md` 5): one entry for each of [`Leaves::leaves_of`].
    pub fn held_leaves(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Result<Vec<bool>, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        self.walk::<AskHeld>(&mut ask, cx, ty)
    }

    /// Whether a type in `cx` is a record whose fields have more leaves than
    /// a value lists, held whole in memory (`lang.md` 5). Nothing is laid
    /// out to say so.
    pub fn held_whole(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Result<bool, LeafError> {
        let mut ask = Ask { judge, names };
        self.stack.clear();
        Ok(self.walk::<AskWhole>(&mut ask, cx, ty)?.1)
    }

    /// What a variant made for a type held whole in memory is, or `None` for
    /// any other variant.
    pub fn memory_variant(&self, id: VariantId) -> Option<&MemoryVariant> {
        self.in_memory.get(&id)
    }

    /// The layout of the cell behind a `Pointer(T)` in `cx`: that of `T`,
    /// when it has a size that is known. Nothing for any other type.
    pub fn cell_lay(
        &mut self,
        judge: &mut Judge<'_>,
        names: &dyn Fn(Name) -> String,
        cx: &Context,
        ty: &Value,
    ) -> Option<Lay> {
        let forced = whnf(judge, ty).ok()?;
        let pointer = judge.signature.builtins().global(Known::MemoryPointer);
        let of = match forced.kind() {
            ValueKind::Global(id, spine, ..) if pointer == Some(*id) => match spine.as_ref() {
                [Elim::App(args)] => args.first().cloned()?,
                _ => return None,
            },
            _ => return None,
        };
        self.lay_of(judge, names, cx, &of).ok()
    }

    // ---- the walk ------------------------------------------------------------

    /// What `A` asks of a type in `cx`. The walk is the same for every
    /// answer: the type is unfolded at its head; `Text` bare, a type stuck on
    /// an erased value and a type that holds itself have no layout; a type
    /// with no size answers as such; and each answer is kept by the key of
    /// the type. Only what each shape gives is the answer's own.
    fn walk<A: Answer>(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        ty: &Value,
    ) -> Result<A::Out, LeafError> {
        if self.stack.len() >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let forced = whnf(ask.judge, ty)?;
        // `Text` has no size of its own and is held behind a `Pointer`
        // (`lang.md` 5): bare, it is no runtime value at all.
        if is_bare_str(ask, &forced) {
            return Err(NoLayout::BareStr.into());
        }
        if self.declared_of(&forced).is_none() && size::no_byte(ask.judge, cx, &forced)? {
            return A::no_size();
        }
        if let Some(why) = stuck(ask, &forced)? {
            return Err(why.into());
        }
        // A tuple type is its fields, each walked and kept by its own key,
        // and holds itself only through a type with a former. It has no key:
        // its key would be compared with every other by conversion, and the
        // statement of a field of class `ghost`, which no layout reads, can cost
        // more to tell apart from another than the whole walk does.
        if matches!(forced.kind(), ValueKind::TupleTy(..)) {
            return self
                .compute::<A>(ask, cx, &forced, None)
                .and_then(|found| A::fits(self, &found).map(|()| found));
        }
        let key = self.key_of(ask, cx, &forced)?;
        if let Some(found) = A::kept(self).get(&key) {
            return Ok(found.clone());
        }
        if let Some(why) = self.refused.get(&key) {
            return Err(why.clone().into());
        }
        let outermost = self.stack.is_empty();
        let result = self
            .compute::<A>(ask, cx, &forced, Some(key))
            .and_then(|found| A::fits(self, &found).map(|()| found));
        match &result {
            Ok(found) => {
                A::kept(self).insert(key, found.clone());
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

    /// What `A` asks of a forced type with a size that no table holds yet,
    /// with the type on the stack of types being walked while its parts are.
    fn compute<A: Answer>(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        forced: &Value,
        key: Option<TypeKey>,
    ) -> Result<A::Out, LeafError> {
        let plain = Stacked {
            former: None,
            key,
            args: Vec::new(),
        };
        match self.shape(ask, cx, forced)? {
            Shape::Scalar(ty, fact) => Ok(A::scalar(ty, fact)),
            Shape::Array { of, length } => {
                self.stack.push(plain);
                let found = self.walk::<A>(ask, cx, &of);
                self.stack.pop();
                match A::times(ask, found?, &length) {
                    // More leaves than a value lists: the array is held in
                    // memory, and its value is the address of the block.
                    Err(LeafError::TooMany) => A::held(),
                    other => other,
                }
            }
            // The same value at alignment 1.
            Shape::Unaligned { of } => {
                self.stack.push(plain);
                let found = self.walk::<A>(ask, cx, &of);
                self.stack.pop();
                found.map(A::unaligned)
            }
            Shape::Record {
                former,
                args,
                ctor,
                fields,
                inner,
            } => {
                self.enter(ask, former, key, args)?;
                let members = self.members::<A>(ask, &inner, &fields);
                self.stack.pop();
                // Proofs narrow the fields of a constructor of a named
                // `type` only, read in its declaration: a tuple type has
                // none (`lang.md` 5).
                let members = match ctor {
                    Some(ctor) => A::narrow(self, ask, ctor, &fields, members?)?,
                    None => members?,
                };
                A::record(self, ask, former, &fields, members)
            }
            Shape::Variant {
                former,
                args,
                ctors,
            } => {
                self.enter(ask, Some(former), key, args)?;
                let found = A::variant(self, ask, former, ctors);
                self.stack.pop();
                found
            }
        }
    }

    /// Puts a record or a variant on the stack of types being walked, or
    /// says that it holds itself (`lang.md` 5): the same type met again, or
    /// its former met again at `Type` arguments that are larger than the
    /// earlier ones.
    fn enter(
        &mut self,
        ask: &mut Ask<'_, '_>,
        former: Option<TypeConId>,
        key: Option<TypeKey>,
        args: Vec<Option<TypeKey>>,
    ) -> Result<(), LeafError> {
        if let Some(former) = former {
            for stacked in self.stack.iter().filter(|one| one.former == Some(former)) {
                if stacked.key == key || self.keys.larger(ask.judge, &args, &stacked.args)? {
                    return Err(NoLayout::HoldsItself(former).into());
                }
            }
        }
        self.stack.push(Stacked { former, key, args });
        Ok(())
    }

    /// The answer of each field of a record, `None` for a field that takes
    /// no part in it: one that does not exist, or one that exists and still
    /// has no size. `inner` is the context the fields stand in, every field
    /// in it.
    fn members<A: Answer>(
        &mut self,
        ask: &mut Ask<'_, '_>,
        inner: &Context,
        fields: &[Field],
    ) -> Result<Vec<Option<A::Out>>, LeafError> {
        let mut members = Vec::with_capacity(fields.len());
        for field in fields {
            members.push(match field.presence {
                Presence::Erased => None,
                Presence::Empty => self.empty::<A>(ask, inner, &field.ty)?,
                Presence::Leaves => match self.walk::<A>(ask, inner, &field.ty) {
                    Ok(found) => Some(found),
                    Err(LeafError::NoLayout(NoLayout::NoSize)) => {
                        self.empty::<A>(ask, inner, &field.ty)?
                    }
                    Err(error) => return Err(error),
                },
            });
        }
        Ok(members)
    }

    /// What a field of no size is among the fields of a record: no byte at
    /// the alignment its layout has, which only a layout reads (`lang.md`
    /// 5). An array of no element aligns the record as its element does.
    fn empty<A: Answer>(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        ty: &Value,
    ) -> Result<Option<A::Out>, LeafError> {
        Ok(size::laid(ask.judge, cx, ty)?
            .and_then(|laid| u64::try_from(laid.numbers().align).ok())
            .and_then(A::empty))
    }

    /// What each field of a record holds in memory, each unsigned integer
    /// that proofs beside it bound narrowed to the values they leave
    /// (`lang.md` 5). The bounds are the kernel's, read off the telescope
    /// the constructor declares its fields by ([`size::proven`]). A bound
    /// that leaves every value says nothing, and one that leaves none is no
    /// bound: the type has no value then, which no layout reads.
    fn narrowed(
        &self,
        ask: &mut Ask<'_, '_>,
        ctor: CtorId,
        fields: &[Field],
        lays: Vec<Option<Lay>>,
    ) -> Result<Vec<Option<Lay>>, LeafError> {
        let own = ask
            .judge
            .signature
            .ctor(ctor)
            .ok_or(CoreError::BadId)?
            .own_fields;
        let binders = ask
            .judge
            .store
            .telescope(own)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut out = Vec::with_capacity(lays.len());
        for (place, (lay, field)) in lays.into_iter().zip(fields).enumerate() {
            let narrowed = match &lay {
                Some(Lay::Leaf(of)) if self.unsigned_of(ask, &field.ty)? == Some(*of) => of
                    .bits()
                    .and_then(|bits| size::proven(ask.judge, &binders, place, bits))
                    .and_then(|(low, high)| bounded(*of, Some(low), Some(high))),
                _ => None,
            };
            out.push(narrowed.or(lay));
        }
        Ok(out)
    }

    /// The runtime type of a forced type that is an unsigned integer type
    /// of `fixed_integers.lus`, and `None` for any other type. Only a field of an
    /// unsigned integer type is narrowed (`lang.md` 5): not a signed one,
    /// nor a record that holds one integer.
    fn unsigned_of(&self, ask: &mut Ask<'_, '_>, forced: &Value) -> Result<Option<Ty>, LeafError> {
        let ValueKind::Global(_, spine, ..) = forced.kind() else {
            return Ok(None);
        };
        if self.declared_of(forced) != Some(Declared::Integer) {
            return Ok(None);
        }
        Ok(match integer_of_keys(ask.judge, spine)? {
            (false, ty) => Some(ty),
            (true, _) => None,
        })
    }

    // ---- structs, variants and names -------------------------------------------

    /// The struct of a record from what its fields hold, made the first time
    /// a record of this former with these fields is laid out.
    fn make_struct(
        &mut self,
        ask: &Ask<'_, '_>,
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
    fn shape(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        forced: &Value,
    ) -> Result<Shape, LeafError> {
        match forced.kind() {
            ValueKind::Global(id, spine, ..) => {
                match self.declared_of(forced) {
                    // `Thread(R)` is one word whatever `R` is: the address
                    // of the block of the thread (`lang.md` 5).
                    // The handle of a thread says nothing of a cell.
                    Some(Declared::Thread) => {
                        return Ok(Shape::Scalar(Ty::Ptr, LeafFact::None));
                    }
                    Some(Declared::Integer) => {
                        let (_, ty) = integer_of_keys(ask.judge, spine)?;
                        return Ok(Shape::Scalar(ty, LeafFact::None));
                    }
                    Some(Declared::Float) => {
                        let ty = float_of_key(ask.judge, spine)?;
                        return Ok(Shape::Scalar(ty, LeafFact::None));
                    }
                    Some(Declared::Vector) => {
                        let ty = vector_of_keys(ask.judge, spine)?;
                        return Ok(Shape::Scalar(Ty::Vector(ty), LeafFact::None));
                    }
                    Some(Declared::Byte) => return Ok(Shape::Scalar(Ty::Byte, LeafFact::None)),
                    Some(Declared::Unaligned) => {
                        let of = match spine.as_ref() {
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
                let builtins = *ask.judge.signature.builtins();
                // `Pointer(T)` is one word whatever `T` is, the address of a cell
                // (`lang.md` 5): `T` is not looked into, so a record may hold
                // the address of its own type, and `Pointer(Text)` has a layout. It
                // is never null, and says nothing of its cell: the right to use
                // it is a token, which no signature shows.
                if builtins.global(Known::MemoryPointer) == Some(*id)
                    && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                {
                    return Ok(Shape::Scalar(Ty::Ptr, LeafFact::Address));
                }
                // `Array(T, n)` of the prelude, where it is a global.
                if builtins.global(Known::PreludeArray) == Some(*id)
                    && let [Elim::App(args)] = spine.as_ref()
                    && let [of, length] = args.as_ref()
                {
                    return Ok(Shape::Array {
                        of: of.clone(),
                        length: length.clone(),
                    });
                }
                let decl = ask.judge.signature.global(*id).ok_or(CoreError::BadId)?;
                if decl.kind == GlobalKind::Extern {
                    return Err(NoLayout::UnknownExtern(*id).into());
                }
                Err(LeafError::Internal("a global with a size stands as a type"))
            }
            ValueKind::Pi(..) => Ok(Shape::Scalar(Ty::Code, LeafFact::None)),
            ValueKind::Array(of, length) => Ok(Shape::Array {
                of: of.clone(),
                length: length.clone(),
            }),
            ValueKind::TupleTy(telescope, _) => {
                let (fields, inner) = opened_fields(ask.judge, cx, telescope)?;
                check_type_fields(ask, &fields, &inner)?;
                Ok(Shape::Record {
                    former: None,
                    args: Vec::new(),
                    ctor: None,
                    fields,
                    inner,
                })
            }
            ValueKind::TypeCon(id, args, ..) => self.inductive(ask, cx, forced, *id, args),
            _ => Err(LeafError::Internal(
                "a value that is no type stands as a type",
            )),
        }
    }

    /// The shape of a `type` applied to its parameters and its indices.
    fn inductive(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        forced: &Value,
        id: TypeConId,
        args: &[Value],
    ) -> Result<Shape, LeafError> {
        let decl = ask.judge.signature.type_con(id).ok_or(CoreError::BadId)?;
        let (params_id, indices, ctors) = (decl.own_params, decl.own_indices, decl.ctors.clone());
        let store = ask.judge.store;
        let params = store.telescope_len(params_id) as usize;
        if args.len() != params.saturating_add(store.telescope_len(indices) as usize) {
            return Err(LeafError::Internal(
                "a type former that is not given every argument",
            ));
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
        let type_args = self.type_args(ask, cx, params_id, &given)?;
        // A type whose other constructors are never built is the one that
        // is, alone (`lang.md` 5).
        let ctors = match size::built_alone(ask.judge, cx, forced)? {
            Some(alone) => vec![alone],
            None => ctors,
        };
        let mut opened = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let (fields, inner) = opened_ctor_fields(ask.judge, cx, ctor, &given)?;
            check_type_fields(ask, &fields, &inner)?;
            opened.push(Opened {
                ctor,
                fields,
                inner,
            });
        }
        // A type of several constructors that needs no tag is its fields
        // alone, and its bytes tell no constructor (`lang.md` 5): it is held
        // whole.
        if opened.len() >= 2 {
            let tagged = !size::untagged(ask.judge, cx.depth(), forced)?;
            return Ok(Shape::Variant {
                former: id,
                args: type_args,
                ctors: Ctors {
                    ctors: opened,
                    tagged,
                },
            });
        }
        match opened.pop() {
            Some(Opened {
                ctor,
                fields,
                inner,
            }) => Ok(Shape::Record {
                former: Some(id),
                args: type_args,
                ctor: Some(ctor),
                fields,
                inner,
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
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        params: lus_term::ids::TelescopeId,
        given: &[Value],
    ) -> Result<Vec<Option<TypeKey>>, LeafError> {
        let telescope = Telescope::of_term(Env::new(), params);
        let binders = eval::binders(ask.judge, &telescope, Origin::CHECKER)?;
        let mut out = Vec::with_capacity(binders.len());
        for (at, (binder, arg)) in binders.iter().zip(given.iter()).enumerate() {
            let earlier = given.get(..at).unwrap_or(&[]);
            let ty = eval::binder_type(ask.judge, &telescope, binder, earlier)?;
            out.push(if is_type_or_family(ask.judge, cx.depth(), &ty)? {
                Some(self.key_of(ask, cx, arg)?)
            } else {
                None
            });
        }
        Ok(out)
    }

    /// Whether a type of several constructors is held whole in memory
    /// (`lang.md` 5): it has no tag, a field of a constructor holds an array
    /// held in memory, or its constructors together hold more scalars than a
    /// variant in registers lists. A variant in registers lists its tag and
    /// every scalar of every constructor, those of a variant inside counted
    /// the same way, as the verifier counts them.
    fn holds_held(&mut self, ask: &mut Ask<'_, '_>, ctors: &Ctors) -> Result<bool, LeafError> {
        if !ctors.tagged {
            return Ok(true);
        }
        for one in &ctors.ctors {
            let held = self.members::<AskHeld>(ask, &one.inner, &one.fields)?;
            if held.into_iter().flatten().flatten().any(|one| one) {
                return Ok(true);
            }
        }
        let mut scalars = 1u64;
        for one in &ctors.ctors {
            let members = self.members::<AskLeaves>(ask, &one.inner, &one.fields)?;
            for leaf in members.into_iter().flatten().flatten() {
                scalars = scalars.saturating_add(self.scalars_of(leaf, 0)?);
            }
        }
        Ok(scalars > MOST_LEAVES)
    }

    /// How many scalars a leaf takes in a variant in registers: one, or the
    /// tag and every scalar of every constructor of a variant.
    fn scalars_of(&self, leaf: Ty, rec: usize) -> Result<u64, LeafError> {
        let Ty::Variant(id) = leaf else {
            return Ok(1);
        };
        if rec >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let def = self
            .builder
            .program()
            .variants
            .get(id.index() as usize)
            .ok_or(LeafError::Internal("a variant the program does not hold"))?;
        let mut scalars = 1u64;
        for ctor in &def.ctors {
            for field in &ctor.fields {
                let one = self.scalars_of(*field, rec.saturating_add(1))?;
                scalars = scalars.saturating_add(one);
            }
        }
        Ok(scalars)
    }

    /// The variant in memory of a type held whole, made the first time a
    /// type of this former with these leaves in memory is asked for, with
    /// the variant of its tag beside it when it has one.
    fn make_memory_variant(
        &mut self,
        ask: &mut Ask<'_, '_>,
        former: TypeConId,
        ctors: Ctors,
    ) -> Result<VariantId, LeafError> {
        let Ctors { ctors, tagged } = ctors;
        let mut found = Vec::with_capacity(ctors.len());
        let mut lays = Vec::with_capacity(ctors.len());
        for one in ctors {
            let members = self.members::<AskLay>(ask, &one.inner, &one.fields)?;
            let members = self.narrowed(ask, one.ctor, &one.fields, members)?;
            let own: Vec<Lay> = members.into_iter().flatten().collect();
            let mut leaves = Vec::new();
            for lay in &own {
                self.memory_leaves(lay, &mut leaves, 0)?;
            }
            found.push((one.ctor, leaves, in_memory(&own)));
            lays.push(own);
        }
        let entry = (tagged, (former, found));
        if let Some(id) = self.memory.get(&entry) {
            return Ok(*id);
        }
        let base = rewrite(&former_text(ask, former)?);
        let mut defs = Vec::with_capacity(entry.1.1.len());
        let mut tags = Vec::with_capacity(entry.1.1.len());
        for (ctor, leaves, memory) in &entry.1.1 {
            let decl = ask.judge.signature.ctor(*ctor).ok_or(CoreError::BadId)?;
            let name = rewrite(&(ask.names)(decl.name));
            tags.push(CtorDef {
                name: name.clone(),
                fields: Vec::new(),
                memory: None,
            });
            defs.push(CtorDef {
                name,
                fields: leaves.clone(),
                memory: memory.clone(),
            });
        }
        let name = self.free_name(&format!("{base}_held"));
        let (id, tag) = if tagged {
            let width = tag_width(ask, former)?;
            let id = self.declare_variant(&name, defs, width)?;
            let name = self.free_name(&format!("{base}_tag"));
            (id, Some(self.declare_variant(&name, tags, width)?))
        } else {
            (self.builder.untagged_variant(&name, defs)?, None)
        };
        self.memory.insert(entry, id);
        self.in_memory
            .insert(id, MemoryVariant { tag, ctors: lays });
        Ok(id)
    }

    /// Every leaf of what a place of this layout holds, in order, an array
    /// unrolled: the leaves of a constructor in memory.
    fn memory_leaves(&self, lay: &Lay, out: &mut Vec<Ty>, rec: usize) -> Result<(), LeafError> {
        if rec >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match lay {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => out.push(*ty),
            Lay::Unaligned(of) => self.memory_leaves(of, out, next)?,
            Lay::Struct(id) => {
                let fields = self
                    .builder
                    .program()
                    .layout(*id)
                    .map(|def| def.fields.clone())
                    .ok_or(LeafError::Internal("a struct the program does not hold"))?;
                for field in &fields {
                    self.memory_leaves(field, out, next)?;
                }
            }
            Lay::Array { of, count } => {
                let mut one = Vec::new();
                self.memory_leaves(of, &mut one, next)?;
                for _ in 0..*count {
                    out.extend_from_slice(&one);
                }
            }
        }
        Ok(())
    }

    /// The variant of a type of two constructors or more, made the first time
    /// a type of this former with these leaves is asked for.
    fn make_variant(
        &mut self,
        ask: &mut Ask<'_, '_>,
        former: TypeConId,
        ctors: Vec<(CtorId, Vec<Ty>, Option<Vec<Lay>>)>,
    ) -> Result<VariantId, LeafError> {
        let entry = (former, ctors);
        if let Some(id) = self.variants.get(&entry) {
            return Ok(*id);
        }
        let mut defs: Vec<CtorDef> = Vec::with_capacity(entry.1.len());
        for (ctor, fields, memory) in &entry.1 {
            let decl = ask.judge.signature.ctor(*ctor).ok_or(CoreError::BadId)?;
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
                memory: memory.clone(),
            });
        }
        let mut base = rewrite(&former_text(ask, former)?);
        for (_, fields, _) in &entry.1 {
            for leaf in fields {
                base.push('_');
                base.push_str(&self.leaf_text(*leaf));
            }
        }
        let name = self.free_name(&base);
        let width = tag_width(ask, former)?;
        let id = self.declare_variant(&name, defs, width)?;
        self.variants.insert(entry, id);
        Ok(id)
    }

    /// Declares a variant, with a tag of the bytes `width` where its type
    /// fixes them (`lang.md` 2.2, 5).
    fn declare_variant(
        &mut self,
        name: &str,
        ctors: Vec<CtorDef>,
        width: Option<u32>,
    ) -> Result<VariantId, LeafError> {
        Ok(match width {
            Some(width) => self.builder.tagged_variant(name, ctors, width)?,
            None => self.builder.variant(name, ctors)?,
        })
    }

    /// How a leaf is written in the name of a variant: as the text form
    /// writes its type.
    fn leaf_text(&self, leaf: Ty) -> String {
        match leaf {
            Ty::I64 => "i64".to_string(),
            Ty::I8 => "i8".to_string(),
            Ty::I16 => "i16".to_string(),
            Ty::I32 => "i32".to_string(),
            Ty::F32 => "f32".to_string(),
            Ty::F64 => "f64".to_string(),
            Ty::Vector(vector) => vector.text(),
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

    /// The key of a type in `cx`, the variables of `cx` folded.
    fn key_of(
        &mut self,
        ask: &mut Ask<'_, '_>,
        cx: &Context,
        ty: &Value,
    ) -> Result<TypeKey, LeafError> {
        Ok(self.keys.key(ask.judge, cx.depth(), ty)?)
    }
}

/// What a walk over a type asks of it ([`Leaves::walk`]): what each shape
/// gives, and where the answers are kept.
trait Answer {
    type Out: Clone;

    /// The answers kept, by the key of the type.
    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, Self::Out>;

    /// The answer of a type with no size.
    fn no_size() -> Result<Self::Out, LeafError>;

    /// What a field of no size whose layout has this alignment is among the
    /// fields of a record, or `None` where it takes no part. It holds no
    /// leaf and takes no byte, and keeps its alignment (`lang.md` 5): only
    /// where the record lies does that count.
    fn empty(align: u64) -> Option<Self::Out> {
        let _ = align;
        None
    }

    /// One scalar, with what it is as an address.
    fn scalar(ty: Ty, fact: LeafFact) -> Self::Out;

    /// `[T; n]`, from the answer of `T` and the length, a `Natural` that has to
    /// be closed for the array to have a layout (`lang.md` 2.10).
    fn times(ask: &mut Ask<'_, '_>, one: Self::Out, length: &Value)
    -> Result<Self::Out, LeafError>;

    /// An array of more leaves than a value lists, held in memory: one
    /// leaf, the address of the block that holds it (`lang.md` 5).
    fn held() -> Result<Self::Out, LeafError>;

    /// `Unaligned(T)`, from the answer of `T`.
    fn unaligned(of: Self::Out) -> Self::Out;

    /// The answer of each field of a record, with each unsigned integer
    /// that proofs beside it bound narrowed to the values they leave
    /// (`lang.md` 5). Only a layout reads a bound, so every other answer is
    /// kept as it is.
    fn narrow(
        _table: &Leaves,
        _ask: &mut Ask<'_, '_>,
        _ctor: CtorId,
        _fields: &[Field],
        members: Vec<Option<Self::Out>>,
    ) -> Result<Vec<Option<Self::Out>>, LeafError> {
        Ok(members)
    }

    /// A tuple type or a type of one constructor, from the answer of each
    /// field that takes part in it.
    fn record(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        former: Option<TypeConId>,
        fields: &[Field],
        members: Vec<Option<Self::Out>>,
    ) -> Result<Self::Out, LeafError>;

    /// A type of two constructors or more, from the fields of each.
    fn variant(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        former: TypeConId,
        ctors: Ctors,
    ) -> Result<Self::Out, LeafError>;

    /// Refuses the answer of a type that has no layout although each of
    /// its parts has one: a type too large (`lang.md` 5). Only the layout
    /// can tell, so every other answer is accepted.
    fn fits(_table: &Leaves, _found: &Self::Out) -> Result<(), LeafError> {
        Ok(())
    }
}

/// The leaves of a type: `[]` for a type with no size, one leaf for a
/// scalar, an address, a function type or a variant, the leaves of each
/// field that exists for a record, and those of the element once per
/// element for an array.
struct AskLeaves;

impl Answer for AskLeaves {
    type Out = Vec<Ty>;

    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, Vec<Ty>> {
        &mut table.leaves
    }

    fn no_size() -> Result<Vec<Ty>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(ty: Ty, _: LeafFact) -> Vec<Ty> {
        vec![ty]
    }

    fn times(ask: &mut Ask<'_, '_>, one: Vec<Ty>, length: &Value) -> Result<Vec<Ty>, LeafError> {
        repeated(ask, one, length)
    }

    fn held() -> Result<Vec<Ty>, LeafError> {
        Ok(vec![Ty::Ptr])
    }

    fn unaligned(of: Vec<Ty>) -> Vec<Ty> {
        of
    }

    fn record(
        _: &mut Leaves,
        _: &mut Ask<'_, '_>,
        _: Option<TypeConId>,
        _: &[Field],
        members: Vec<Option<Vec<Ty>>>,
    ) -> Result<Vec<Ty>, LeafError> {
        let all: Vec<Ty> = members.into_iter().flatten().flatten().collect();
        // Past what a value lists, the record is held whole in memory.
        Ok(match past_the_bound(all.len()) {
            true => vec![Ty::Ptr],
            false => all,
        })
    }

    /// One leaf, the variant of the former with the leaves of each
    /// constructor.
    fn variant(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        former: TypeConId,
        ctors: Ctors,
    ) -> Result<Vec<Ty>, LeafError> {
        // The variant lays its leaves out itself, so one that holds a held
        // array is held whole, and so is one with no tag, whose bytes tell
        // no constructor: its value is the address of its block.
        if table.holds_held(ask, &ctors)? {
            return Ok(vec![Ty::Ptr]);
        }
        let mut found = Vec::with_capacity(ctors.ctors.len());
        for one in ctors.ctors {
            let members = table.members::<AskLeaves>(ask, &one.inner, &one.fields)?;
            let leaves = members.into_iter().flatten().flatten().collect();
            // The variant is laid out in memory, in a cell, with each field
            // as its own layout says (`lang.md` 5): a record keeps its
            // padding there.
            let lays = table.members::<AskLay>(ask, &one.inner, &one.fields)?;
            let lays = table.narrowed(ask, one.ctor, &one.fields, lays)?;
            let lays: Vec<Lay> = lays.into_iter().flatten().collect();
            found.push((one.ctor, leaves, in_memory(&lays)));
        }
        let id = table.make_variant(ask, former, found)?;
        Ok(vec![Ty::Variant(id)])
    }
}

/// What a place in memory of a type holds: its one leaf, an array, or the
/// struct of a record of more leaves, with nested records nested. It is read
/// from the shape of the type and not from its leaves, so that an array of
/// any length has a layout, even one too long to be a value.
struct AskLay;

impl Answer for AskLay {
    type Out = Lay;

    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, Lay> {
        &mut table.lays
    }

    fn no_size() -> Result<Lay, LeafError> {
        Err(NoLayout::NoSize.into())
    }

    /// No element of an integer as wide as the alignment: no byte, at that
    /// alignment, as C lays out an array of no element.
    fn empty(align: u64) -> Option<Lay> {
        let ty = match align {
            8 => Ty::I64,
            4 => Ty::I32,
            2 => Ty::I16,
            _ => return None,
        };
        Some(Lay::array(Lay::Leaf(ty), 0))
    }

    fn scalar(ty: Ty, _: LeafFact) -> Lay {
        Lay::Leaf(ty)
    }

    /// `n` times what `T` holds (`lang.md` 5). An element with no size has
    /// no answer, and the array has none either, whatever the length.
    fn times(ask: &mut Ask<'_, '_>, one: Lay, length: &Value) -> Result<Lay, LeafError> {
        Ok(Lay::array(one, count_of(ask, length)?))
    }

    /// A layout is never past the bound: it is read from the shape.
    fn held() -> Result<Lay, LeafError> {
        Err(LeafError::Internal("a layout was asked as a held array"))
    }

    fn unaligned(of: Lay) -> Lay {
        Lay::unaligned(of)
    }

    fn narrow(
        table: &Leaves,
        ask: &mut Ask<'_, '_>,
        ctor: CtorId,
        fields: &[Field],
        members: Vec<Option<Lay>>,
    ) -> Result<Vec<Option<Lay>>, LeafError> {
        table.narrowed(ask, ctor, fields, members)
    }

    fn record(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        former: Option<TypeConId>,
        _: &[Field],
        members: Vec<Option<Lay>>,
    ) -> Result<Lay, LeafError> {
        let lays: Vec<Lay> = members.into_iter().flatten().collect();
        match lays.as_slice() {
            [] => Err(NoLayout::NoSize.into()),
            // A record of one leaf is that leaf: it needs no struct, and its
            // one field is at the address of the record. A bound stays on
            // it, so a type that holds the record has its niche (`lang.md`
            // 5).
            [one @ (Lay::Leaf(_) | Lay::Bounded { .. })] => Ok(one.clone()),
            _ => table.make_struct(ask, former, lays),
        }
    }

    /// A variant is one leaf, which its leaves make; one held whole is the
    /// variant of its leaves in memory.
    fn variant(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        former: TypeConId,
        ctors: Ctors,
    ) -> Result<Lay, LeafError> {
        if table.holds_held(ask, &ctors)? {
            let id = table.make_memory_variant(ask, former, ctors)?;
            return Ok(Lay::Leaf(Ty::Variant(id)));
        }
        match AskLeaves::variant(table, ask, former, ctors)?.as_slice() {
            [one] => Ok(Lay::Leaf(*one)),
            _ => Err(LeafError::Internal("a variant is not one leaf")),
        }
    }

    /// A type whose size is `2^64` bytes or more has no layout (`lang.md`
    /// 5): no cell of it ends below `2^64`. A leaf is a word at most, or a
    /// variant of leaves, so only an array or a struct can be that large.
    fn fits(table: &Leaves, found: &Lay) -> Result<(), LeafError> {
        let Some(target) = table.target else {
            return Ok(());
        };
        if found.leaf().is_some() {
            return Ok(());
        }
        match lay_alone(table.builder.program(), target, found) {
            Ok(_) => Ok(()),
            Err(LayoutError::Overflow) => Err(NoLayout::TooLarge.into()),
            Err(_) => Err(LeafError::Internal("a layout the walk made has no size")),
        }
    }
}

/// What each leaf of a type is as an address, one entry for each of its
/// leaves: a `Pointer` is one, and every other leaf is nothing.
struct AskFacts;

impl Answer for AskFacts {
    type Out = Vec<LeafFact>;

    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, Vec<LeafFact>> {
        &mut table.facts
    }

    fn no_size() -> Result<Vec<LeafFact>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(_: Ty, fact: LeafFact) -> Vec<LeafFact> {
        vec![fact]
    }

    fn times(
        ask: &mut Ask<'_, '_>,
        one: Vec<LeafFact>,
        length: &Value,
    ) -> Result<Vec<LeafFact>, LeafError> {
        repeated(ask, one, length)
    }

    /// The block of a held array says nothing a `Pointer` says.
    fn held() -> Result<Vec<LeafFact>, LeafError> {
        Ok(vec![LeafFact::None])
    }

    /// A leaf at alignment 1 is a number or a piece of an address, at any
    /// address: nothing.
    fn unaligned(of: Vec<LeafFact>) -> Vec<LeafFact> {
        vec![LeafFact::None; of.len()]
    }

    fn record(
        _: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        _: Option<TypeConId>,
        fields: &[Field],
        members: Vec<Option<Vec<LeafFact>>>,
    ) -> Result<Vec<LeafFact>, LeafError> {
        let powers = powers_beside(ask, fields, &members);
        let mut all: Vec<LeafFact> = members.into_iter().flatten().flatten().collect();
        for at in powers {
            if let Some(slot) = all.get_mut(at) {
                *slot = LeafFact::PowerOfTwo;
            }
        }
        Ok(match past_the_bound(all.len()) {
            true => vec![LeafFact::None],
            false => all,
        })
    }

    /// Which constructor holds a leaf is known only at runtime.
    fn variant(
        _: &mut Leaves,
        _: &mut Ask<'_, '_>,
        _: TypeConId,
        _: Ctors,
    ) -> Result<Vec<LeafFact>, LeafError> {
        Ok(vec![LeafFact::None])
    }
}

/// The leaves of a record that a field beside them says are powers of two
/// (`lower::facts`), by their place among its leaves: each the one leaf of
/// a field that is an unsigned integer.
fn powers_beside(
    ask: &Ask<'_, '_>,
    fields: &[Field],
    members: &[Option<Vec<LeafFact>>],
) -> Vec<usize> {
    let mut starts = Vec::with_capacity(members.len());
    let mut at = 0usize;
    for member in members {
        starts.push(at);
        at = at.saturating_add(member.as_ref().map_or(0, Vec::len));
    }
    let mut found = Vec::new();
    for field in fields {
        let Some(level) = power_of_two(ask.judge, &field.ty) else {
            continue;
        };
        let Some(place) = fields.iter().position(|one| one.level == level) else {
            continue;
        };
        if let (Some(Some(leaves)), Some(start)) = (members.get(place), starts.get(place))
            && leaves.len() == 1
        {
            found.push(*start);
        }
    }
    found
}

/// Which leaves of a type are the address of an array held in memory, one
/// entry for each of its leaves.
struct AskHeld;

impl Answer for AskHeld {
    type Out = Vec<bool>;

    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, Vec<bool>> {
        &mut table.held
    }

    fn no_size() -> Result<Vec<bool>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(_: Ty, _: LeafFact) -> Vec<bool> {
        vec![false]
    }

    fn times(
        ask: &mut Ask<'_, '_>,
        one: Vec<bool>,
        length: &Value,
    ) -> Result<Vec<bool>, LeafError> {
        repeated(ask, one, length)
    }

    fn held() -> Result<Vec<bool>, LeafError> {
        Ok(vec![true])
    }

    fn unaligned(of: Vec<bool>) -> Vec<bool> {
        of
    }

    fn record(
        _: &mut Leaves,
        _: &mut Ask<'_, '_>,
        _: Option<TypeConId>,
        _: &[Field],
        members: Vec<Option<Vec<bool>>>,
    ) -> Result<Vec<bool>, LeafError> {
        let all: Vec<bool> = members.into_iter().flatten().flatten().collect();
        Ok(match past_the_bound(all.len()) {
            true => vec![true],
            false => all,
        })
    }

    /// A variant is one leaf, the address of its block when it is held
    /// whole.
    fn variant(
        table: &mut Leaves,
        ask: &mut Ask<'_, '_>,
        _: TypeConId,
        ctors: Ctors,
    ) -> Result<Vec<bool>, LeafError> {
        Ok(vec![table.holds_held(ask, &ctors)?])
    }
}

/// How many leaves a type lists, and whether it is a record held whole: a
/// record of more leaves than a value lists is one leaf, as [`AskLeaves`]
/// gives it.
struct AskWhole;

impl Answer for AskWhole {
    type Out = (u64, bool);

    fn kept(table: &mut Leaves) -> &mut BTreeMap<TypeKey, (u64, bool)> {
        &mut table.whole
    }

    fn no_size() -> Result<(u64, bool), LeafError> {
        Ok((0, false))
    }

    fn scalar(_: Ty, _: LeafFact) -> (u64, bool) {
        (1, false)
    }

    fn times(
        ask: &mut Ask<'_, '_>,
        one: (u64, bool),
        length: &Value,
    ) -> Result<(u64, bool), LeafError> {
        if one.0 == 0 {
            return Ok((0, false));
        }
        let count = count_of(ask, length)?;
        let total = one
            .0
            .checked_mul(count)
            .filter(|total| *total <= MOST_LEAVES)
            .ok_or(LeafError::TooMany)?;
        Ok((total, false))
    }

    fn held() -> Result<(u64, bool), LeafError> {
        Ok((1, false))
    }

    fn unaligned(of: (u64, bool)) -> (u64, bool) {
        of
    }

    fn record(
        _: &mut Leaves,
        _: &mut Ask<'_, '_>,
        _: Option<TypeConId>,
        _: &[Field],
        members: Vec<Option<(u64, bool)>>,
    ) -> Result<(u64, bool), LeafError> {
        let all = members
            .into_iter()
            .flatten()
            .fold(0u64, |sum, (count, _)| sum.saturating_add(count));
        Ok(match all > MOST_LEAVES {
            true => (1, true),
            false => (all, false),
        })
    }

    fn variant(
        _: &mut Leaves,
        _: &mut Ask<'_, '_>,
        _: TypeConId,
        _: Ctors,
    ) -> Result<(u64, bool), LeafError> {
        Ok((1, false))
    }
}

/// The answer of an element once for each element of `[T; n]`, as a struct
/// that holds the array lists its leaves in the runtime IR. An element with
/// no leaf gives none whatever the length, since the array then has no size
/// (`lang.md` 3.3); otherwise the length has to be closed, and a list
/// longer than [`MOST_LEAVES`] is `TooMany`: the array is held in memory.
fn repeated<T: Clone>(
    ask: &mut Ask<'_, '_>,
    one: Vec<T>,
    length: &Value,
) -> Result<Vec<T>, LeafError> {
    if one.is_empty() {
        return Ok(Vec::new());
    }
    let count = count_of(ask, length)?;
    let total = u64::try_from(one.len())
        .ok()
        .and_then(|width| width.checked_mul(count))
        .filter(|total| *total <= MOST_LEAVES)
        .ok_or(LeafError::TooMany)?;
    let mut found = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
    for _ in 0..count {
        found.extend_from_slice(&one);
    }
    Ok(found)
}

/// What the fields of a constructor hold in memory, when one of them is a
/// struct, an array, at alignment 1 or a bounded integer, and `None` when
/// each is its one leaf: the variant then lays the leaves out itself. A
/// bounded integer keeps its place in memory so that its niche is read
/// (`lang.md` 5).
fn in_memory(lays: &[Lay]) -> Option<Vec<Lay>> {
    let leaves_only = lays.iter().all(|lay| matches!(lay, Lay::Leaf(_)));
    (!leaves_only).then(|| lays.to_vec())
}

/// Whether a record of this many leaves is past what a value lists, and so
/// held whole in memory (`lang.md` 5).
fn past_the_bound(leaves: usize) -> bool {
    u64::try_from(leaves).map_or(true, |count| count > MOST_LEAVES)
}

/// What a closed value of `Sign` or of `Width` of `fixed_integers.lus` says: its
/// constructor, as the builtins name it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntegerKey {
    /// `.Unsigned` or `.Signed`: true for the signed one.
    Sign(bool),
    /// `.Bits8`, `.Bits16`, `.Bits32` or `.Bits64`: the runtime type of that width.
    Width(Ty),
}

/// The bytes of the tag the definition of a former fixes with
/// `#[tagged(W)]` (`lang.md` 2.2, 5), or `None` where it fixes none.
fn tag_width(ask: &Ask<'_, '_>, former: TypeConId) -> Result<Option<u32>, LeafError> {
    let decl = ask
        .judge
        .signature
        .type_con(former)
        .ok_or(CoreError::BadId)?;
    Ok(decl.tagged)
}

/// The key a value is, when it is a constructor of `Sign` or of `Width`
/// with no field. `None` for anything else, a key that is not closed too.
pub fn integer_key(judge: &mut Judge<'_>, value: &Value) -> Result<Option<IntegerKey>, Refusal> {
    let value = whnf(judge, value)?;
    let ValueKind::Ctor(ctor, fields, ..) = value.kind() else {
        return Ok(None);
    };
    if !fields.is_empty() {
        return Ok(None);
    }
    let builtins = judge.signature.builtins();
    if builtins.ctor(Known::FixedIntegersSignSigned) == Some(*ctor) {
        return Ok(Some(IntegerKey::Sign(true)));
    }
    if builtins.ctor(Known::FixedIntegersSignUnsigned) == Some(*ctor) {
        return Ok(Some(IntegerKey::Sign(false)));
    }
    let at = builtins
        .ctors(Known::WIDTHS)
        .iter()
        .position(|known| *known == Some(*ctor));
    Ok(at
        .and_then(|at| [Ty::I8, Ty::I16, Ty::I32, Ty::I64].get(at).copied())
        .map(IntegerKey::Width))
}

/// The sign and the width `Integer` of `fixed_integers.lus` is applied to: one
/// `Sign` and one `Width`, each closed, since a layout is asked at an
/// instance and both are keys there (`lang.md` 2.15 and 5).
fn integer_of_keys(judge: &mut Judge<'_>, spine: &[Elim]) -> Result<(bool, Ty), LeafError> {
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
            match integer_key(judge, arg)? {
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

/// The runtime type of the precision `Float` of `floats.lus` is applied to,
/// which is closed at its instance, since it is a key there (`lang.md` 2.15
/// and 5).
fn float_of_key(judge: &mut Judge<'_>, spine: &[Elim]) -> Result<Ty, LeafError> {
    let [Elim::App(args)] = spine else {
        return Err(LeafError::Internal(
            "a float type is taken apart where a type stands",
        ));
    };
    let [precision] = args.as_ref() else {
        return Err(LeafError::Internal(
            "a float type of other than one precision",
        ));
    };
    match precision_of(judge, precision)? {
        Some(lus_term::float::Precision::Single) => Ok(Ty::F32),
        Some(lus_term::float::Precision::Double) => Ok(Ty::F64),
        None => Err(LeafError::Internal(
            "a float type whose precision is not closed at its instance",
        )),
    }
}

/// The runtime type of a vector type of `simd.lus`, `Vector(sign, width,
/// lanes)`, whose width and count are closed at its instance, since they are
/// keys there (`lang.md` 2.15 and 5). Its sign is in the instructions that
/// read it, as an integer's is.
fn vector_of_keys(judge: &mut Judge<'_>, spine: &[Elim]) -> Result<VectorTy, LeafError> {
    let [Elim::App(args)] = spine else {
        return Err(LeafError::Internal(
            "a vector type is taken apart where a type stands",
        ));
    };
    let [_, width, lanes] = args.as_ref() else {
        return Err(LeafError::Internal(
            "a vector type of other than a sign, a width and lanes",
        ));
    };
    let lane = match integer_key(judge, width)? {
        Some(IntegerKey::Width(lane)) => Some(lane),
        _ => None,
    };
    let count = size::lane_count(judge, lanes)?;
    match (lane, count) {
        (Some(lane), Some(count)) => VectorTy::new(lane, count).ok_or(LeafError::Internal(
            "a vector type the runtime IR has no type of",
        )),
        _ => Err(LeafError::Internal(
            "a vector type whose width or count is not closed at its instance",
        )),
    }
}

/// The integer `of` narrowed to the values from `low` to `high` of its
/// bits, a side that is not given taken as wide as the integer, or `None`
/// where that leaves every value or none (`lang.md` 5).
fn bounded(of: Ty, low: Option<BigUint>, high: Option<BigUint>) -> Option<Lay> {
    let top = u128::MAX >> (128 - of.bits()?);
    let lo = low.map_or(0, |low| u128::try_from(low).unwrap_or(u128::MAX));
    let hi = high.map_or(top, |high| {
        u128::try_from(high).unwrap_or(u128::MAX).min(top)
    });
    (lo <= hi && (lo > 0 || hi < top)).then_some(Lay::Bounded { of, lo, hi })
}

/// Refuses a runtime field whose type mentions a field of the same
/// telescope that is a `Type` or a family (`lang.md` 5): what it holds would
/// depend on a type that is not there. A `Type` field no runtime field
/// mentions changes nothing about the bytes, and neither does one that only
/// a function type mentions: a function value is a code address, whatever
/// its binders' types (`lang.md` 2.5).
fn check_type_fields(
    ask: &mut Ask<'_, '_>,
    fields: &[Field],
    inner: &Context,
) -> Result<(), LeafError> {
    let binders: Vec<Lvl> = fields
        .iter()
        .filter(|field| field.binds_type)
        .map(|field| field.level)
        .collect();
    if binders.is_empty() {
        return Ok(());
    }
    for field in fields.iter().filter(|field| {
        field.presence == Presence::Leaves && !matches!(field.ty.kind(), ValueKind::Pi(..))
    }) {
        if names_any(ask.judge, inner.depth(), &field.ty, &binders, 0)? {
            return Err(NoLayout::TypeInAField.into());
        }
    }
    Ok(())
}

/// Whether `value`, standing under `depth` variables, names one of the
/// variables `levels`. A closure is opened at fresh variables past `depth`
/// and its body read, so a variable its environment holds and its body never
/// reads is not named: a tuple type opened under a `Type` field holds that
/// field in its environment whatever its fields are.
fn names_any(
    judge: &mut Judge<'_>,
    depth: Lvl,
    value: &Value,
    levels: &[Lvl],
    rec: usize,
) -> Result<bool, LeafError> {
    if rec >= MAX_DEPTH as usize {
        return Err(LeafError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let spine_names = |judge: &mut Judge<'_>, spine: &[Elim]| -> Result<bool, LeafError> {
        for elim in spine {
            match elim {
                Elim::App(args) => {
                    for arg in args.iter() {
                        if names_any(judge, depth, arg, levels, next)? {
                            return Ok(true);
                        }
                    }
                }
                Elim::Proj(_) => {}
                // What the branches of a waiting `match` read is not known
                // without them: the environment they stand in is read whole.
                Elim::Match(_, env) => {
                    for level in levels {
                        if env_mentions(env, *level) {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        Ok(false)
    };
    match value.kind() {
        ValueKind::Var(found, spine) => Ok(levels.contains(found) || spine_names(judge, spine)?),
        ValueKind::Global(_, spine, ..) | ValueKind::Decided(_, spine, _) => {
            spine_names(judge, spine)
        }
        ValueKind::Fix(_, env, spine) => {
            Ok(levels.iter().any(|level| env_mentions(env, *level)) || spine_names(judge, spine)?)
        }
        ValueKind::TypeCon(_, args, ..) | ValueKind::Ctor(_, args, ..) | ValueKind::Tuple(args) => {
            for arg in args.iter() {
                if names_any(judge, depth, arg, levels, next)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        ValueKind::Array(a, b) | ValueKind::ValueAt(a, b) | ValueKind::FrozenValue(a, b) => {
            Ok(names_any(judge, depth, a, levels, next)?
                || names_any(judge, depth, b, levels, next)?)
        }
        ValueKind::Frame(a) | ValueKind::FieldAt(a, _) | ValueKind::ArmAt(a, ..) => {
            names_any(judge, depth, a, levels, next)
        }
        ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
            let bound = telescope_names(judge, depth, telescope, levels, next)?;
            let Some(bound) = bound else {
                return Ok(true);
            };
            let inner = Lvl(depth.0.saturating_add(count(bound.len())));
            let body = eval::open(judge, closure, &bound, Origin::CHECKER)?;
            names_any(judge, inner, &body, levels, next)
        }
        ValueKind::TupleTy(telescope, _) => {
            Ok(telescope_names(judge, depth, telescope, levels, next)?.is_none())
        }
        // A cast and a proof keep what they were made of out of sight: read
        // as naming every variable, so a type that holds one is refused the
        // way a field it might name would be.
        ValueKind::Cast(_) | ValueKind::Proof(_) => Ok(true),
        _ => Ok(false),
    }
}

/// The variables of the binders of a telescope opened past `depth`, or
/// `None` when the type of one of its binders names one of `levels`.
fn telescope_names(
    judge: &mut Judge<'_>,
    depth: Lvl,
    telescope: &Telescope,
    levels: &[Lvl],
    rec: usize,
) -> Result<Option<Vec<Value>>, LeafError> {
    let binders = eval::binders(judge, telescope, Origin::CHECKER)?;
    let mut bound: Vec<Value> = Vec::with_capacity(binders.len());
    for binder in &binders {
        let at = Lvl(depth.0.saturating_add(count(bound.len())));
        let ty = eval::binder_type(judge, telescope, binder, &bound)?;
        if names_any(judge, at, &ty, levels, rec)? {
            return Ok(None);
        }
        bound.push(Value::var(at));
    }
    Ok(Some(bound))
}

/// Whether an environment may hold the variable `level`.
fn env_mentions(env: &Env, level: Lvl) -> bool {
    env.reach().may_mention(level)
}

/// Why a forced type is stuck and has no layout, with the erased value it
/// is stuck on, or `None` when it is not stuck (`lang.md` 5). A type is stuck when a `match` or a field waits on a
/// value, when it is a call of a definition that does not reduce, or when it
/// is a variable: the variable of a field that binds a `Type`.
fn stuck(ask: &mut Ask<'_, '_>, forced: &Value) -> Result<Option<NoLayout<Value>>, LeafError> {
    let waits = |spine: &[Elim]| {
        spine
            .iter()
            .any(|elim| matches!(elim, Elim::Match(..) | Elim::Proj(..)))
    };
    // The value it is stuck on is the head with what applies to it before
    // the first `match` that waits: `n` of `match n { .. }`, `x.len` of a
    // `match` on that field, or the call that does not reduce.
    let before = |spine: &Spine| -> Spine {
        spine
            .iter()
            .take_while(|elim| !matches!(elim, Elim::Match(..)))
            .cloned()
            .collect()
    };
    let on = match forced.kind() {
        // A bare variable in a type stands for a `Type` a field binds.
        ValueKind::Var(_, spine) if spine.is_empty() => return Ok(Some(NoLayout::TypeInAField)),
        // What a binding of a call that is no term names, a new value that
        // never unfolds (rule 6 of `lang.md` 1.3), and the content of a cell
        // are erased values like a variable, and a type that waits on one is
        // stuck on it (`lang.md` 2.10).
        ValueKind::Var(level, spine) => Value::new(ValueKind::Var(*level, before(spine))),
        ValueKind::Fix(id, env, spine) => {
            Value::new(ValueKind::Fix(*id, env.clone(), before(spine)))
        }
        ValueKind::Decided(id, spine, env) => {
            Value::new(ValueKind::Decided(*id, before(spine), env.clone()))
        }
        ValueKind::Global(id, spine, instance) => {
            let decl = ask.judge.signature.global(*id).ok_or(CoreError::BadId)?;
            if !waits(spine) && decl.kind != GlobalKind::Def {
                return Ok(None);
            }
            Value::new(ValueKind::Global(*id, before(spine), instance.clone()))
        }
        // A cast that does not compute waits on what it does not see, and
        // an address, a part and a token are values no layout reads.
        ValueKind::Cast(_)
        | ValueKind::Proof(_)
        | ValueKind::FieldAt(..)
        | ValueKind::ArmAt(..)
        | ValueKind::ConstantAt(_)
        | ValueKind::ValueAt(..) => forced.clone(),
        _ => return Ok(None),
    };
    Ok(Some(NoLayout::StuckOnErased(on)))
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

/// Whether a forced type is `Text` itself, not behind a `Pointer`.
fn is_bare_str(ask: &Ask<'_, '_>, forced: &Value) -> bool {
    let text = ask.judge.signature.builtins().global(Known::EffectsText);
    matches!(forced.kind(), ValueKind::Global(id, spine, ..)
        if spine.is_empty() && text == Some(*id))
}

/// The length of an array as a count, when it is closed: a `Natural` literal, or
/// `succ` and `zero` around one. A length that runs has no layout, and the
/// answer names the length as it was written: "`[u64; natural(count)]` has no
/// layout here: `count` runs" (`lang.md` 2.10). A length past 64 bits is past
/// what any machine holds.
fn count_of(ask: &mut Ask<'_, '_>, length: &Value) -> Result<u64, LeafError> {
    let builtins = *ask.judge.signature.builtins();
    let mut current = whnf(ask.judge, length)?;
    let mut layers = 0u64;
    for _ in 0..MAX_DEPTH {
        let pred = match current.kind() {
            ValueKind::Nat(number) => {
                return u64::try_from(number)
                    .ok()
                    .and_then(|base| base.checked_add(layers))
                    .ok_or(LeafError::TooDeep);
            }
            ValueKind::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
            {
                return Ok(layers);
            }
            ValueKind::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id)
                    && args.len() == 1 =>
            {
                args.first().cloned().ok_or(CoreError::Malformed)?
            }
            _ => return Err(NoLayout::LengthRuns(length.clone()).into()),
        };
        layers = layers.checked_add(1).ok_or(LeafError::TooDeep)?;
        current = whnf(ask.judge, &pred)?;
    }
    Err(LeafError::TooDeep)
}

/// The name of a type former as declared.
fn former_text(ask: &Ask<'_, '_>, id: TypeConId) -> Result<String, LeafError> {
    let decl = ask.judge.signature.type_con(id).ok_or(CoreError::BadId)?;
    Ok((ask.names)(decl.name))
}

/// A count of binders as a number of levels.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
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
        assert!(!LeafError::TooMany.is_internal());
        assert!(LeafError::Core(CoreError::BadId).is_internal());
        assert!(LeafError::Internal("test").is_internal());
        assert!(matches!(
            LeafError::from(CoreError::TooDeep),
            LeafError::TooDeep
        ));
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
}
