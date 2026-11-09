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
//! **Keys.** Every type is asked with the depth of its scope, and its key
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

use std::collections::BTreeMap;

use lus_core::check::nosize::no_size;
use lus_core::eval::{Cx, eval, force};
use lus_core::level::LevelGraph;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, Mark, Name, TelescopeId, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::Binder;

use super::erase::{Field, Presence, is_type_or_family, open_ctor_fields, open_fields};
use super::facts::{LeafFact, power_of_two};
use super::names::rewrite;
use super::types::{TypeKeys, free_levels};
use super::{NoLayout, TypeKey};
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
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LeafError {
    /// The type has no layout, for this reason (LUS6002, `lang.md` 5).
    NoLayout(NoLayout),
    /// Types are nested deeper than the walk goes, or a term deeper than the
    /// core reads: a limit of the compiler (LUS9002).
    TooDeep,
    /// The type holds more leaves than the runtime IR lists: a limit of the
    /// compiler (LUS9002).
    TooMany,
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

impl From<NoLayout> for LeafError {
    fn from(why: NoLayout) -> Self {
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
    pub fn all<'r>(cx: &Cx<'r>) -> [(Declared, Option<GlobalId>); 6] {
        let builtins = cx.signature().builtins();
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

/// Whether the backend has a layout for a declared type (`lang.md` 2.2):
/// one of those whose layout section 5 states, as the checker reads them.
pub fn in_table<'r>(cx: &Cx<'r>, id: GlobalId) -> bool {
    lus_core::layout::declared(cx, id).is_some()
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

/// The constructors of a type of two constructors or more, each with its
/// fields, and whether the type needs a tag (`lang.md` 3.3).
struct Ctors<'r> {
    ctors: Vec<(CtorId, Vec<Field<'r>>)>,
    tagged: bool,
}

/// A struct as it is kept: its former, or `None` for a tuple type, then the
/// layout of each field that exists.
type StructEntry = (Option<TypeConId>, Vec<Lay>);

/// The leaves and the layout of every type the lowering asks about, with the
/// table of keys and the builder of the program they go into. It owns both,
/// since every variant and every struct it makes goes into that program.
#[derive(Default)]
pub struct Leaves<'r> {
    keys: TypeKeys<'r>,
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
    refused: BTreeMap<TypeKey, NoLayout>,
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

/// What every step of the walk reads: the core, the graph of levels that
/// conversion writes to, and the text of a name.
struct Ask<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
}

/// What a type is made of, read from its head.
enum Shape<'r> {
    /// One scalar, and what it is as an address.
    Scalar(Ty, LeafFact),
    /// `[T; n]`: the element type and the length, a `Natural` that has to be
    /// closed for the array to have a layout (`lang.md` 2.10).
    Array { of: Value<'r>, length: Value<'r> },
    /// `Unaligned(T)`: what `T` is made of, at alignment 1.
    Unaligned { of: Value<'r> },
    /// A tuple type, or a type of one constructor: its fields in order,
    /// and the telescope they are declared by.
    Record {
        former: Option<TypeConId>,
        args: Vec<Option<TypeKey>>,
        fields: Vec<Field<'r>>,
        telescope: TelescopeId,
    },
    /// A type of two constructors or more: the fields of each, and whether
    /// it needs a tag (`lang.md` 3.3).
    Variant {
        former: TypeConId,
        args: Vec<Option<TypeKey>>,
        ctors: Vec<(CtorId, Vec<Field<'r>>)>,
        tagged: bool,
    },
}

impl<'r> Leaves<'r> {
    /// A table with no type and an empty program.
    pub fn new() -> Self {
        Leaves::default()
    }

    /// A table that starts from the keys another step interned already, so
    /// that both number them alike.
    pub fn with_keys(keys: TypeKeys<'r>) -> Self {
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
    pub fn declare_types(&mut self, cx: &Cx<'r>) {
        let signature = cx.signature();
        for (declared, id) in Declared::all(cx) {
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
    fn declared_of(&self, forced: &Value<'r>) -> Option<Declared> {
        match forced {
            Value::Rigid(Head::Global(id, ..), spine)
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
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        ty: &Value<'r>,
    ) -> Result<Option<(bool, Ty)>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        let forced = force(ask.cx, *ty)?;
        let Value::Rigid(Head::Global(..), spine) = &forced else {
            return Ok(None);
        };
        match self.declared_of(&forced) {
            Some(Declared::Integer) => integer_of_keys(&mut ask, spine).map(Some),
            _ => Ok(None),
        }
    }

    /// The table of keys.
    pub fn keys(&self) -> &TypeKeys<'r> {
        &self.keys
    }

    /// The table of keys, to intern a type of an instance in it.
    pub fn keys_mut(&mut self) -> &mut TypeKeys<'r> {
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

    /// Every type laid out so far: its term under the one binder of the
    /// placeholder, and what a place in memory of it holds.
    pub fn laid(&self) -> Vec<(TermId, Lay)> {
        self.lays
            .iter()
            .filter_map(|(key, lay)| Some((self.keys.term(*key)?, lay.clone())))
            .collect()
    }

    /// The table of keys and the builder, once the walk is done.
    pub fn into_parts(self) -> (TypeKeys<'r>, Builder) {
        (self.keys, self.builder)
    }

    /// The leaves of a type that stands under `depth` variables: `[]` for a
    /// type with no size, one leaf for a scalar, an address, a function
    /// type or a variant, the leaves of each field that exists for
    /// a record, and those of the element once per element for an array,
    /// or one address for an array held in memory. `names` gives the text
    /// of a name.
    pub fn leaves_of(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Vec<Ty>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.walk::<AskLeaves>(&mut ask, depth, ty)
    }

    /// What a place in memory of a type under `depth` variables holds: its
    /// one leaf, an array, or the struct of a record of more leaves, with
    /// nested records nested. A type with no size has none, which is
    /// `NoLayout::NoSize`, and neither has `Text` bare, `NoLayout::BareStr`.
    pub fn lay_of(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Lay, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.walk::<AskLay>(&mut ask, depth, ty)
    }

    /// The number of field `field` of a record under `depth` variables among
    /// the fields that exist, which is the field of its struct that
    /// `FieldAddr` names. `None` when that field does not exist, or when the
    /// type is no record. A record of one leaf has no struct: the caller
    /// uses the base address itself for its one field that exists.
    pub fn field_index(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        record: &Value<'r>,
        field: u32,
    ) -> Result<Option<u32>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        // A record with no layout has no struct to address into, and one with
        // no size has no field in memory.
        match self.walk::<AskLay>(&mut ask, depth, record) {
            Ok(_) => {}
            Err(LeafError::NoLayout(NoLayout::NoSize)) => return Ok(None),
            Err(error) => return Err(error),
        }
        let forced = force(ask.cx, *record)?;
        // A tuple type has no key, as [`Leaves::walk`] says, and its table
        // is made again.
        let key = match forced {
            Value::TupleTy(..) => None,
            _ => Some(self.key_of(&mut ask, depth, &forced)?),
        };
        let table = match key.and_then(|key| self.indices.get(&key)) {
            Some(table) => table.clone(),
            None => {
                let Shape::Record {
                    former,
                    args,
                    fields,
                    ..
                } = self.shape(&mut ask, depth, &forced)?
                else {
                    return Ok(None);
                };
                self.enter(&ask, former, key, args)?;
                let members = self.members::<AskLay>(&mut ask, depth, &fields);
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
    /// type of several constructors under `depth` variables (`lang.md`
    /// 2.10): the number of the constructor in its variant, and the number
    /// of the field among the fields of that constructor that take part in
    /// memory, `None` for one that does not. `Ok(None)` when the type is laid
    /// out as a record, as a type that only builds one constructor is
    /// (`lang.md` 5): [`Leaves::field_index`] numbers its fields.
    #[allow(clippy::too_many_arguments)]
    pub fn ctor_field_index(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
        ctor: CtorId,
        field: u32,
    ) -> Result<Option<(u32, Option<u32>)>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        let forced = force(ask.cx, *ty)?;
        let Shape::Variant {
            former,
            args,
            ctors,
            ..
        } = self.shape(&mut ask, depth, &forced)?
        else {
            return Ok(None);
        };
        // The variant of the type is made by its layout.
        self.walk::<AskLay>(&mut ask, depth, ty)?;
        let key = self.key_of(&mut ask, depth, &forced)?;
        let (number, fields) = ctors
            .into_iter()
            .enumerate()
            .find(|(_, (one, _))| *one == ctor)
            .map(|(number, (_, fields))| (number, fields))
            .ok_or(LeafError::Internal("a constructor of another type"))?;
        self.enter(&ask, Some(former), Some(key), args)?;
        let members = self.members::<AskLay>(&mut ask, depth, &fields);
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

    /// What each leaf of a type under `depth` variables is as an address
    /// (`lang.md` 2.10): a `Pointer` is one, and every other leaf is nothing.
    /// There is one entry for each of [`Leaves::leaves_of`]. A leaf inside a
    /// variant is nothing: which constructor holds it is known only at
    /// runtime.
    pub fn leaf_facts(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Vec<LeafFact>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        // The leaves first: they make the variants the type holds, which the
        // facts do not look into.
        self.walk::<AskLeaves>(&mut ask, depth, ty)?;
        self.walk::<AskFacts>(&mut ask, depth, ty)
    }

    /// Which leaves of a type under `depth` variables are the address of an
    /// array held in memory (`lang.md` 5): one entry for each of
    /// [`Leaves::leaves_of`].
    pub fn held_leaves(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Vec<bool>, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        self.walk::<AskHeld>(&mut ask, depth, ty)
    }

    /// Whether a type under `depth` variables is a record whose fields
    /// have more leaves than a value lists, held whole in memory
    /// (`lang.md` 5). Nothing is laid out to say so.
    pub fn held_whole(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<bool, LeafError> {
        let mut ask = Ask { cx, levels, names };
        self.stack.clear();
        Ok(self.walk::<AskWhole>(&mut ask, depth, ty)?.1)
    }

    /// What a variant made for a type held whole in memory is, or `None` for
    /// any other variant.
    pub fn memory_variant(&self, id: VariantId) -> Option<&MemoryVariant> {
        self.in_memory.get(&id)
    }

    /// The layout of the cell behind a `Pointer(T)` under `depth` variables:
    /// that of `T`, when it has a size that is known. Nothing for any other
    /// type.
    pub fn cell_lay(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Option<Lay> {
        let forced = force(cx, *ty).ok()?;
        let builtins = *cx.signature().builtins();
        let of = match &forced {
            Value::Rigid(Head::Global(id, ..), spine)
                if builtins.global(Known::MemoryPointer) == Some(*id) =>
            {
                match spine.as_slice() {
                    [Elim::App(args)] => args.first().cloned()?,
                    _ => return None,
                }
            }
            _ => return None,
        };
        self.lay_of(cx, levels, names, depth, &of).ok()
    }

    // ---- the walk ------------------------------------------------------------

    /// What `A` asks of a type under `depth` variables. The walk is the same
    /// for every answer: the type is forced; `Text` bare, a type stuck on an
    /// erased value and a type that holds itself have no layout; a type with
    /// no size answers as such; and each answer is kept by the key of the
    /// type. Only what each shape gives is the answer's own.
    fn walk<A: Answer<'r>>(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<A::Out, LeafError> {
        if self.stack.len() >= MAX_NESTING {
            return Err(LeafError::TooDeep);
        }
        let forced = force(ask.cx, *ty)?;
        // `Text` has no size of its own and is held behind a `Pointer`
        // (`lang.md` 5): bare, it is no runtime value at all.
        if is_bare_str(ask, &forced) {
            return Err(NoLayout::BareStr.into());
        }
        if self.declared_of(&forced).is_none()
            && no_size(ask.cx, ask.levels, depth, &forced, &[], &[])?.is_yes()
        {
            return A::no_size();
        }
        if let Some(why) = stuck(ask, depth, &forced)? {
            return Err(why.into());
        }
        // A tuple type is its fields, each walked and kept by its own key,
        // and holds itself only through a type with a former. It has no key:
        // its key would be compared with every other by conversion, and the
        // statement of a field of class `ghost`, which no layout reads, can cost
        // more to tell apart from another than the whole walk does.
        if matches!(forced, Value::TupleTy(..)) {
            return self
                .compute::<A>(ask, depth, &forced, None)
                .and_then(|found| A::fits(self, &found).map(|()| found));
        }
        let key = self.key_of(ask, depth, &forced)?;
        if let Some(found) = A::kept(self).get(&key) {
            return Ok(found.clone());
        }
        if let Some(why) = self.refused.get(&key) {
            return Err(why.clone().into());
        }
        let outermost = self.stack.is_empty();
        let result = self
            .compute::<A>(ask, depth, &forced, Some(key))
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
    fn compute<A: Answer<'r>>(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        forced: &Value<'r>,
        key: Option<TypeKey>,
    ) -> Result<A::Out, LeafError> {
        let plain = Stacked {
            former: None,
            key,
            args: Vec::new(),
        };
        match self.shape(ask, depth, forced)? {
            Shape::Scalar(ty, fact) => Ok(A::scalar(ty, fact)),
            Shape::Array { of, length } => {
                self.stack.push(plain);
                let found = self.walk::<A>(ask, depth, &of);
                self.stack.pop();
                match A::times(ask, depth, found?, &length) {
                    // More leaves than a value lists: the array is held in
                    // memory, and its value is the address of the block.
                    Err(LeafError::TooMany) => A::held(),
                    other => other,
                }
            }
            // The same value at alignment 1.
            Shape::Unaligned { of } => {
                self.stack.push(plain);
                let found = self.walk::<A>(ask, depth, &of);
                self.stack.pop();
                found.map(A::unaligned)
            }
            Shape::Record {
                former,
                args,
                fields,
                telescope,
            } => {
                self.enter(ask, former, key, args)?;
                let members = self.members::<A>(ask, depth, &fields);
                self.stack.pop();
                // Proofs narrow the fields of a constructor of a named
                // `type` only, read in its declaration: a tuple type has
                // none (`lang.md` 5).
                let members = match former {
                    Some(_) => A::narrow(self, ask, telescope, &fields, members?)?,
                    None => members?,
                };
                A::record(self, ask, former, &fields, members)
            }
            Shape::Variant {
                former,
                args,
                ctors,
                tagged,
            } => {
                self.enter(ask, Some(former), key, args)?;
                let found = A::variant(self, ask, depth, former, Ctors { ctors, tagged });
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
        ask: &Ask<'_, 'r>,
        former: Option<TypeConId>,
        key: Option<TypeKey>,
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

    /// The answer of each field of a record, `None` for a field that takes
    /// no part in it: one that does not exist, or one that exists and still
    /// has no size.
    fn members<A: Answer<'r>>(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        fields: &[Field<'r>],
    ) -> Result<Vec<Option<A::Out>>, LeafError> {
        let under = above(fields, depth);
        let mut members = Vec::with_capacity(fields.len());
        for field in fields {
            members.push(match field.presence {
                Presence::Erased => None,
                Presence::Empty => self.empty::<A>(ask, under, &field.ty)?,
                Presence::Leaves => match self.walk::<A>(ask, under, &field.ty) {
                    Ok(found) => Some(found),
                    Err(LeafError::NoLayout(NoLayout::NoSize)) => {
                        self.empty::<A>(ask, under, &field.ty)?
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
    fn empty<A: Answer<'r>>(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Option<A::Out>, LeafError> {
        let lookup = |_: Lvl| None;
        let locals = lus_core::class::Locals::Lookup(depth, &lookup);
        Ok(lus_core::layout::size_align(ask.cx, locals, ty)?
            .and_then(|(_, align)| u64::try_from(align).ok())
            .and_then(A::empty))
    }

    /// What each field of a record holds in memory, each unsigned integer
    /// that proofs beside it bound narrowed to the values they leave
    /// (`lang.md` 5). The proofs are read as the checker reads them, off the
    /// telescope the record is declared by: a field held at `ghost` whose type
    /// is written `NaturalLess(natural(f), c)`, `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))` or
    /// `NaturalLessOrEqual(c, natural(f))`, `c` a numeral, and several at once intersect. A
    /// bound that leaves every value says nothing, and one that leaves none
    /// is no bound: the type has no value then, which no layout reads.
    fn narrowed(
        &self,
        ask: &mut Ask<'_, 'r>,
        telescope: TelescopeId,
        fields: &[Field<'r>],
        lays: Vec<Option<Lay>>,
    ) -> Result<Vec<Option<Lay>>, LeafError> {
        let binders = ask
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let zero: Vec<bool> = fields
            .iter()
            .map(|field| field.mark == Mark::Erased)
            .collect();
        let proven = lus_core::layout::proven(ask.cx, &binders, &zero);
        let mut out = Vec::with_capacity(lays.len());
        for ((lay, field), (low, high)) in lays.into_iter().zip(fields).zip(proven) {
            let narrowed = match (&lay, low.is_some() || high.is_some()) {
                (Some(Lay::Leaf(of)), true) if self.unsigned_of(ask, &field.ty)? == Some(*of) => {
                    bounded(*of, low, high)
                }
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
    fn unsigned_of(
        &self,
        ask: &mut Ask<'_, 'r>,
        forced: &Value<'r>,
    ) -> Result<Option<Ty>, LeafError> {
        let Value::Rigid(Head::Global(..), spine) = forced else {
            return Ok(None);
        };
        if self.declared_of(forced) != Some(Declared::Integer) {
            return Ok(None);
        }
        Ok(match integer_of_keys(ask, spine)? {
            (false, ty) => Some(ty),
            (true, _) => None,
        })
    }

    // ---- structs, variants and names -------------------------------------------

    /// The struct of a record from what its fields hold, made the first time
    /// a record of this former with these fields is laid out.
    fn make_struct(
        &mut self,
        ask: &Ask<'_, 'r>,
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
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        forced: &Value<'r>,
    ) -> Result<Shape<'r>, LeafError> {
        match forced {
            Value::Rigid(Head::Global(id, ..), spine) => {
                match self.declared_of(forced) {
                    // `Thread(R)` is one word whatever `R` is: the address
                    // of the block of the thread (`lang.md` 5).
                    // The handle of a thread says nothing of a cell.
                    Some(Declared::Thread) => {
                        return Ok(Shape::Scalar(Ty::Ptr, LeafFact::None));
                    }
                    Some(Declared::Integer) => {
                        let (_, ty) = integer_of_keys(ask, spine)?;
                        return Ok(Shape::Scalar(ty, LeafFact::None));
                    }
                    Some(Declared::Float) => {
                        let ty = float_of_key(ask, spine)?;
                        return Ok(Shape::Scalar(ty, LeafFact::None));
                    }
                    Some(Declared::Vector) => {
                        let ty = vector_of_keys(ask, forced)?;
                        return Ok(Shape::Scalar(Ty::Vector(ty), LeafFact::None));
                    }
                    Some(Declared::Byte) => return Ok(Shape::Scalar(Ty::Byte, LeafFact::None)),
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
                let decl = ask.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                if decl.kind == GlobalKind::Extern {
                    return Err(NoLayout::UnknownExtern(*id).into());
                }
                Err(LeafError::Internal("a global with a size stands as a type"))
            }
            Value::Pi(_, _) => Ok(Shape::Scalar(Ty::Code, LeafFact::None)),
            Value::Array(parts) => Ok(Shape::Array {
                of: parts.0,
                length: parts.1,
            }),
            Value::TupleTy(closure, _) => {
                let fields =
                    open_fields(ask.cx, ask.levels, closure.telescope, closure.env, depth)?;
                check_type_fields(ask, &fields, depth)?;
                Ok(Shape::Record {
                    former: None,
                    args: Vec::new(),
                    fields,
                    telescope: closure.telescope,
                })
            }
            Value::TypeCon(id, args, ..) => self.inductive(ask, depth, *id, args),
            _ => Err(LeafError::Internal(
                "a value that is no type stands as a type",
            )),
        }
    }

    /// The shape of a `type` applied to its parameters and its indices.
    fn inductive(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        id: TypeConId,
        args: &[Value<'r>],
    ) -> Result<Shape<'r>, LeafError> {
        let decl = ask.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let (params_id, indices, ctors) = (decl.own_params, decl.own_indices, decl.ctors.clone());
        let store = ask.cx.store();
        let params = store.telescope_len(params_id) as usize;
        if args.len() != params.saturating_add(store.telescope_len(indices) as usize) {
            return Err(LeafError::Internal(
                "a type former that is not given every argument",
            ));
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
        let type_args = self.type_args(ask, depth, params_id, &given)?;
        let under_params = Env::empty().extend(ask.cx.region(), given);
        // A type whose other constructors are never built is the one that
        // is, alone (`lang.md` 5).
        let ctors = match lus_core::layout::built_alone(ask.cx, id, args, depth.0)? {
            Some(alone) => vec![alone],
            None => ctors,
        };
        let mut opened = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let fields = ask
                .cx
                .signature()
                .ctor(ctor)
                .ok_or(CoreError::BadId)?
                .own_fields;
            let fields =
                open_ctor_fields(ask.cx, ask.levels, params_id, fields, under_params, depth)?;
            check_type_fields(ask, &fields, depth)?;
            opened.push((ctor, fields));
        }
        // A type of several constructors that needs no tag is its fields
        // alone, and its bytes tell no constructor (`lang.md` 5): it is held
        // whole.
        if opened.len() >= 2 {
            let lookup = |_: Lvl| None;
            let seen = lus_core::class::Locals::Lookup(depth, &lookup);
            let tagged = lus_core::class::needs_tag(ask.cx, seen, id, args)?;
            return Ok(Shape::Variant {
                former: id,
                args: type_args,
                ctors: opened,
                tagged,
            });
        }
        match opened.pop() {
            Some((ctor, fields)) => Ok(Shape::Record {
                former: Some(id),
                args: type_args,
                fields,
                telescope: ctor_telescope(ask, ctor)?,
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
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        params: lus_term::ids::TelescopeId,
        given: &[Value<'r>],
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
            env = env.push(ask.cx.region(), *arg);
        }
        Ok(out)
    }

    /// Whether a type of several constructors is held whole in memory
    /// (`lang.md` 5): it has no tag, a field of a constructor holds an array
    /// held in memory, or its constructors together hold more scalars than a
    /// variant in registers lists. A variant in registers lists its tag and
    /// every scalar of every constructor, those of a variant inside counted
    /// the same way, as the verifier counts them.
    fn holds_held(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        ctors: &Ctors<'r>,
    ) -> Result<bool, LeafError> {
        if !ctors.tagged {
            return Ok(true);
        }
        for (_, fields) in &ctors.ctors {
            let held = self.members::<AskHeld>(ask, depth, fields)?;
            if held.into_iter().flatten().flatten().any(|one| one) {
                return Ok(true);
            }
        }
        let mut scalars = 1u64;
        for (_, fields) in &ctors.ctors {
            let members = self.members::<AskLeaves>(ask, depth, fields)?;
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
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        former: TypeConId,
        ctors: Ctors<'r>,
    ) -> Result<VariantId, LeafError> {
        let Ctors { ctors, tagged } = ctors;
        let mut found = Vec::with_capacity(ctors.len());
        let mut lays = Vec::with_capacity(ctors.len());
        for (ctor, fields) in ctors {
            let members = self.members::<AskLay>(ask, depth, &fields)?;
            let members = self.narrowed(ask, ctor_telescope(ask, ctor)?, &fields, members)?;
            let own: Vec<Lay> = members.into_iter().flatten().collect();
            let mut leaves = Vec::new();
            for lay in &own {
                self.memory_leaves(lay, &mut leaves, 0)?;
            }
            found.push((ctor, leaves, in_memory(&own)));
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
            let decl = ask.cx.signature().ctor(*ctor).ok_or(CoreError::BadId)?;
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
        ask: &mut Ask<'_, 'r>,
        former: TypeConId,
        ctors: Vec<(CtorId, Vec<Ty>, Option<Vec<Lay>>)>,
    ) -> Result<VariantId, LeafError> {
        let entry = (former, ctors);
        if let Some(id) = self.variants.get(&entry) {
            return Ok(*id);
        }
        let mut defs: Vec<CtorDef> = Vec::with_capacity(entry.1.len());
        for (ctor, fields, memory) in &entry.1 {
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

    /// The key of a type under `depth` variables, the variables folded.
    fn key_of(
        &mut self,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<TypeKey, LeafError> {
        match self.keys.key(ask.cx, ask.levels, depth, ty) {
            Ok(key) => Ok(key),
            Err(CoreError::Malformed) => Err(LeafError::Internal(
                "a type with an unknown or a variable past its scope",
            )),
            Err(error) => Err(error.into()),
        }
    }
}

/// What a walk over a type asks of it ([`Leaves::walk`]): what each shape
/// gives, and where the answers are kept.
trait Answer<'r> {
    type Out: Clone;

    /// The answers kept, by the key of the type.
    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, Self::Out>;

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
    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: Self::Out,
        length: &Value<'r>,
    ) -> Result<Self::Out, LeafError>;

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
        _table: &Leaves<'r>,
        _ask: &mut Ask<'_, 'r>,
        _telescope: TelescopeId,
        _fields: &[Field<'r>],
        members: Vec<Option<Self::Out>>,
    ) -> Result<Vec<Option<Self::Out>>, LeafError> {
        Ok(members)
    }

    /// A tuple type or a type of one constructor, from the answer of each
    /// field that takes part in it.
    fn record(
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        former: Option<TypeConId>,
        fields: &[Field<'r>],
        members: Vec<Option<Self::Out>>,
    ) -> Result<Self::Out, LeafError>;

    /// A type of two constructors or more, from the fields of each.
    fn variant(
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        former: TypeConId,
        ctors: Ctors<'r>,
    ) -> Result<Self::Out, LeafError>;

    /// Refuses the answer of a type that has no layout although each of
    /// its parts has one: a type too large (`lang.md` 5). Only the layout
    /// can tell, so every other answer is accepted.
    fn fits(_table: &Leaves<'r>, _found: &Self::Out) -> Result<(), LeafError> {
        Ok(())
    }
}

/// The leaves of a type: `[]` for a type with no size, one leaf for a
/// scalar, an address, a function type or a variant, the leaves of each
/// field that exists for a record, and those of the element once per
/// element for an array.
struct AskLeaves;

impl<'r> Answer<'r> for AskLeaves {
    type Out = Vec<Ty>;

    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, Vec<Ty>> {
        &mut table.leaves
    }

    fn no_size() -> Result<Vec<Ty>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(ty: Ty, _: LeafFact) -> Vec<Ty> {
        vec![ty]
    }

    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: Vec<Ty>,
        length: &Value<'r>,
    ) -> Result<Vec<Ty>, LeafError> {
        repeated(ask, depth, one, length)
    }

    fn held() -> Result<Vec<Ty>, LeafError> {
        Ok(vec![Ty::Ptr])
    }

    fn unaligned(of: Vec<Ty>) -> Vec<Ty> {
        of
    }

    fn record(
        _: &mut Leaves<'r>,
        _: &mut Ask<'_, 'r>,
        _: Option<TypeConId>,
        _: &[Field<'r>],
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
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        former: TypeConId,
        ctors: Ctors<'r>,
    ) -> Result<Vec<Ty>, LeafError> {
        // The variant lays its leaves out itself, so one that holds a held
        // array is held whole, and so is one with no tag, whose bytes tell
        // no constructor: its value is the address of its block.
        if table.holds_held(ask, depth, &ctors)? {
            return Ok(vec![Ty::Ptr]);
        }
        let mut found = Vec::with_capacity(ctors.ctors.len());
        for (ctor, fields) in ctors.ctors {
            let members = table.members::<AskLeaves>(ask, depth, &fields)?;
            let leaves = members.into_iter().flatten().flatten().collect();
            // The variant is laid out in memory, in a cell, with each field
            // as its own layout says (`lang.md` 5): a record keeps its
            // padding there.
            let lays = table.members::<AskLay>(ask, depth, &fields)?;
            let lays = table.narrowed(ask, ctor_telescope(ask, ctor)?, &fields, lays)?;
            let lays: Vec<Lay> = lays.into_iter().flatten().collect();
            found.push((ctor, leaves, in_memory(&lays)));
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

impl<'r> Answer<'r> for AskLay {
    type Out = Lay;

    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, Lay> {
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
    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: Lay,
        length: &Value<'r>,
    ) -> Result<Lay, LeafError> {
        Ok(Lay::array(one, count_of(ask, depth, length)?))
    }

    /// A layout is never past the bound: it is read from the shape.
    fn held() -> Result<Lay, LeafError> {
        Err(LeafError::Internal("a layout was asked as a held array"))
    }

    fn unaligned(of: Lay) -> Lay {
        Lay::unaligned(of)
    }

    fn narrow(
        table: &Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        telescope: TelescopeId,
        fields: &[Field<'r>],
        members: Vec<Option<Lay>>,
    ) -> Result<Vec<Option<Lay>>, LeafError> {
        table.narrowed(ask, telescope, fields, members)
    }

    fn record(
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        former: Option<TypeConId>,
        _: &[Field<'r>],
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
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        former: TypeConId,
        ctors: Ctors<'r>,
    ) -> Result<Lay, LeafError> {
        if table.holds_held(ask, depth, &ctors)? {
            let id = table.make_memory_variant(ask, depth, former, ctors)?;
            return Ok(Lay::Leaf(Ty::Variant(id)));
        }
        match AskLeaves::variant(table, ask, depth, former, ctors)?.as_slice() {
            [one] => Ok(Lay::Leaf(*one)),
            _ => Err(LeafError::Internal("a variant is not one leaf")),
        }
    }

    /// A type whose size is `2^64` bytes or more has no layout (`lang.md`
    /// 5): no cell of it ends below `2^64`. A leaf is a word at most, or a
    /// variant of leaves, so only an array or a struct can be that large.
    fn fits(table: &Leaves<'r>, found: &Lay) -> Result<(), LeafError> {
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

impl<'r> Answer<'r> for AskFacts {
    type Out = Vec<LeafFact>;

    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, Vec<LeafFact>> {
        &mut table.facts
    }

    fn no_size() -> Result<Vec<LeafFact>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(_: Ty, fact: LeafFact) -> Vec<LeafFact> {
        vec![fact]
    }

    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: Vec<LeafFact>,
        length: &Value<'r>,
    ) -> Result<Vec<LeafFact>, LeafError> {
        repeated(ask, depth, one, length)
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
        _: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        _: Option<TypeConId>,
        fields: &[Field<'r>],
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
        _: &mut Leaves<'r>,
        _: &mut Ask<'_, 'r>,
        _: Lvl,
        _: TypeConId,
        _: Ctors<'r>,
    ) -> Result<Vec<LeafFact>, LeafError> {
        Ok(vec![LeafFact::None])
    }
}

/// The leaves of a record that a field beside them says are powers of two
/// (`lower::facts`), by their place among its leaves: each the one leaf of
/// a field that is an unsigned integer.
fn powers_beside<'r>(
    ask: &Ask<'_, 'r>,
    fields: &[Field<'r>],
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
        let Some(level) = power_of_two(ask.cx, &field.ty) else {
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

impl<'r> Answer<'r> for AskHeld {
    type Out = Vec<bool>;

    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, Vec<bool>> {
        &mut table.held
    }

    fn no_size() -> Result<Vec<bool>, LeafError> {
        Ok(Vec::new())
    }

    fn scalar(_: Ty, _: LeafFact) -> Vec<bool> {
        vec![false]
    }

    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: Vec<bool>,
        length: &Value<'r>,
    ) -> Result<Vec<bool>, LeafError> {
        repeated(ask, depth, one, length)
    }

    fn held() -> Result<Vec<bool>, LeafError> {
        Ok(vec![true])
    }

    fn unaligned(of: Vec<bool>) -> Vec<bool> {
        of
    }

    fn record(
        _: &mut Leaves<'r>,
        _: &mut Ask<'_, 'r>,
        _: Option<TypeConId>,
        _: &[Field<'r>],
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
        table: &mut Leaves<'r>,
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        _: TypeConId,
        ctors: Ctors<'r>,
    ) -> Result<Vec<bool>, LeafError> {
        Ok(vec![table.holds_held(ask, depth, &ctors)?])
    }
}

/// How many leaves a type lists, and whether it is a record held whole: a
/// record of more leaves than a value lists is one leaf, as [`AskLeaves`]
/// gives it.
struct AskWhole;

impl<'r> Answer<'r> for AskWhole {
    type Out = (u64, bool);

    fn kept<'a>(table: &'a mut Leaves<'r>) -> &'a mut BTreeMap<TypeKey, (u64, bool)> {
        &mut table.whole
    }

    fn no_size() -> Result<(u64, bool), LeafError> {
        Ok((0, false))
    }

    fn scalar(_: Ty, _: LeafFact) -> (u64, bool) {
        (1, false)
    }

    fn times(
        ask: &mut Ask<'_, 'r>,
        depth: Lvl,
        one: (u64, bool),
        length: &Value<'r>,
    ) -> Result<(u64, bool), LeafError> {
        if one.0 == 0 {
            return Ok((0, false));
        }
        let count = count_of(ask, depth, length)?;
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
        _: &mut Leaves<'r>,
        _: &mut Ask<'_, 'r>,
        _: Option<TypeConId>,
        _: &[Field<'r>],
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
        _: &mut Leaves<'r>,
        _: &mut Ask<'_, 'r>,
        _: Lvl,
        _: TypeConId,
        _: Ctors<'r>,
    ) -> Result<(u64, bool), LeafError> {
        Ok((1, false))
    }
}

/// The answer of an element once for each element of `[T; n]`, as a struct
/// that holds the array lists its leaves in the runtime IR. An element with
/// no leaf gives none whatever the length, since the array then has no size
/// (`lang.md` 3.3); otherwise the length has to be closed, and a list
/// longer than [`MOST_LEAVES`] is `TooMany`: the array is held in memory.
fn repeated<'r, T: Clone>(
    ask: &mut Ask<'_, 'r>,
    depth: Lvl,
    one: Vec<T>,
    length: &Value<'r>,
) -> Result<Vec<T>, LeafError> {
    if one.is_empty() {
        return Ok(Vec::new());
    }
    let count = count_of(ask, depth, length)?;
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
/// constructor, read by its name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntegerKey {
    /// `.Unsigned` or `.Signed`: true for the signed one.
    Sign(bool),
    /// `.Bits8`, `.Bits16`, `.Bits32` or `.Bits64`: the runtime type of that width.
    Width(Ty),
}

/// The bytes of the tag the definition of a former fixes with
/// `#[tagged(W)]` (`lang.md` 2.2, 5), or `None` where it fixes none.
fn tag_width<'r>(ask: &Ask<'_, 'r>, former: TypeConId) -> Result<Option<u32>, LeafError> {
    let decl = ask
        .cx
        .signature()
        .type_con(former)
        .ok_or(CoreError::BadId)?;
    Ok(decl.tagged)
}

/// The key a value is, when it is a constructor of `Sign` or of `Width`
/// with no field. `None` for anything else, a key that is not closed too.
pub fn integer_key<'r>(
    cx: &mut Cx<'r>,
    names: &dyn Fn(Name) -> String,
    value: &Value<'r>,
) -> Result<Option<IntegerKey>, CoreError> {
    let Value::Ctor(ctor, fields, ..) = force(cx, *value)? else {
        return Ok(None);
    };
    if !fields.is_empty() {
        return Ok(None);
    }
    let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    Ok(match names(decl.name).as_str() {
        "Unsigned" => Some(IntegerKey::Sign(false)),
        "Signed" => Some(IntegerKey::Sign(true)),
        "Bits8" => Some(IntegerKey::Width(Ty::I8)),
        "Bits16" => Some(IntegerKey::Width(Ty::I16)),
        "Bits32" => Some(IntegerKey::Width(Ty::I32)),
        "Bits64" => Some(IntegerKey::Width(Ty::I64)),
        _ => None,
    })
}

/// The sign and the width `Integer` of `fixed_integers.lus` is applied to: one
/// `Sign` and one `Width`, each closed, since a layout is asked at an
/// instance and both are keys there (`lang.md` 2.15 and 5).
fn integer_of_keys<'r>(ask: &mut Ask<'_, 'r>, spine: &[Elim<'r>]) -> Result<(bool, Ty), LeafError> {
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

/// The runtime type of the precision `Float` of `floats.lus` is applied to,
/// which is closed at its instance, since it is a key there (`lang.md` 2.15
/// and 5).
fn float_of_key<'r>(ask: &mut Ask<'_, 'r>, spine: &[Elim<'r>]) -> Result<Ty, LeafError> {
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
    match lus_core::float::precision_at(ask.cx, precision, 0)? {
        Some(lus_term::float::Precision::Single) => Ok(Ty::F32),
        Some(lus_term::float::Precision::Double) => Ok(Ty::F64),
        None => Err(LeafError::Internal(
            "a float type whose precision is not closed at its instance",
        )),
    }
}

/// The runtime type of a vector type of `simd.lus`, whose width and count
/// are closed at its instance, since they are keys there (`lang.md` 2.15 and
/// 5). Its sign is in the instructions that read it, as an integer's is.
fn vector_of_keys<'r>(ask: &mut Ask<'_, 'r>, forced: &Value<'r>) -> Result<VectorTy, LeafError> {
    match lus_core::simd::vector_at(ask.cx, forced, 0)? {
        lus_core::simd::Vector::Closed(shape) => {
            let lane = Ty::of_bits(shape.width.bytes() * 8);
            lane.and_then(|lane| VectorTy::new(lane, shape.lanes.count()))
                .ok_or(LeafError::Internal(
                    "a vector type the runtime IR has no type of",
                ))
        }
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

/// The telescope of the fields of a constructor.
fn ctor_telescope<'r>(ask: &Ask<'_, 'r>, ctor: CtorId) -> Result<TelescopeId, LeafError> {
    Ok(ask
        .cx
        .signature()
        .ctor(ctor)
        .ok_or(CoreError::BadId)?
        .own_fields)
}

/// The depth above every field of a telescope that [`open_fields`] opened
/// at `depth`: where their types are asked.
fn above<'r>(fields: &[Field<'r>], depth: Lvl) -> Lvl {
    fields
        .last()
        .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)))
}

/// Refuses a runtime field whose type mentions a field of the same
/// telescope that is a `Type` or a family (`lang.md` 5): what it holds would
/// depend on a type that is not there. A `Type` field no runtime field
/// mentions changes nothing about the bytes, and neither does one that only
/// a function type mentions: a function value is a code address, whatever
/// its binders' types (`lang.md` 2.5).
fn check_type_fields<'r>(
    ask: &mut Ask<'_, 'r>,
    fields: &[Field<'r>],
    depth: Lvl,
) -> Result<(), LeafError> {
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
        .filter(|field| field.presence == Presence::Leaves && !matches!(field.ty, Value::Pi(..)))
    {
        let term = quote(ask.cx, under, &field.ty, QuoteMode::Folded)?;
        let mentioned = free_levels(ask.cx, term, under)?;
        if mentioned.iter().any(|level| binders.contains(level)) {
            return Err(NoLayout::TypeInAField.into());
        }
    }
    Ok(())
}

/// Why a forced type is stuck and has no layout, with the erased value it
/// is stuck on, or `None` when it is not stuck (`lang.md` 5). A type is stuck when a `match` or a field waits on a
/// value, when it is a call of a definition that does not reduce, or when it
/// is a variable: the variable of a field that binds a `Type`.
fn stuck<'r>(
    ask: &mut Ask<'_, 'r>,
    depth: Lvl,
    forced: &Value<'r>,
) -> Result<Option<NoLayout>, LeafError> {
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
        // A cast that does not compute waits on what it does not see.
        Head::Var(_)
        | Head::Fix(..)
        | Head::Decided(..)
        | Head::Bound(..)
        | Head::Form(_)
        | Head::Cast(_)
        | Head::Ap(_) => true,
        Head::Global(id, ..) => {
            let decl = ask.cx.signature().global(*id).ok_or(CoreError::BadId)?;
            waits || decl.kind == GlobalKind::Def
        }
    };
    if !stuck {
        return Ok(None);
    }
    // The value it is stuck on is the head with what applies to it before
    // the first `match` that waits: `n` of `match n { .. }`, `x.len` of a
    // `match` on that field, or the call that does not reduce.
    let before = spine
        .iter()
        .position(|elim| matches!(elim, Elim::Match(..)))
        .unwrap_or(spine.len());
    let on = Value::Rigid(
        *head,
        Spine::of(ask.cx.region(), &spine[..before.min(spine.len())]),
    );
    let term = quote(ask.cx, depth, &on, QuoteMode::Folded)?;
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

/// Whether a forced type is `Text` itself, not behind a `Pointer`.
fn is_bare_str<'r>(ask: &Ask<'_, 'r>, forced: &Value<'r>) -> bool {
    let builtins = ask.cx.signature().builtins();
    matches!(forced, Value::Rigid(Head::Global(id, ..), spine)
        if spine.is_empty() && builtins.global(Known::EffectsText) == Some(*id))
}

/// The length of an array as a count, when it is closed: a `Natural` literal, or
/// `succ` and `zero` around one. A length that runs has no layout, and the
/// answer names the length as it was written: "`[u64; natural(count)]` has no
/// layout here: `count` runs" (`lang.md` 2.10). A length past 64 bits is past
/// what any machine holds.
fn count_of<'r>(ask: &mut Ask<'_, 'r>, depth: Lvl, length: &Value<'r>) -> Result<u64, LeafError> {
    let builtins = *ask.cx.signature().builtins();
    let mut current = force(ask.cx, *length)?;
    let mut layers = 0u64;
    for _ in 0..MAX_DEPTH {
        match current {
            Value::Nat(number) => {
                return u64::try_from(&*number)
                    .ok()
                    .and_then(|base| base.checked_add(layers))
                    .ok_or(LeafError::TooDeep);
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalZero) == Some(id) && args.is_empty() =>
            {
                return Ok(layers);
            }
            Value::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(id) && args.len() == 1 =>
            {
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
fn former_text<'r>(ask: &Ask<'_, 'r>, id: TypeConId) -> Result<String, LeafError> {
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
        assert!(!LeafError::TooMany.is_internal());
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
            ty: Value::integer(lus_term::integer::IntegerType::U64, 0),
            mark: lus_term::ids::Mark::Many,
            level: Lvl(level),
            presence: Presence::Leaves,
            binds_type: false,
        };
        assert_eq!(above(&[], Lvl(3)), Lvl(3));
        assert_eq!(above(&[field(4), field(5)], Lvl(3)), Lvl(6));
    }
}
