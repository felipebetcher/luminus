//! Size, alignment and field offsets of a layout, per target.
//!
//! `lang.md` section 5: a struct is laid out as the C compiler of the target
//! does, `[T; n]` is `n` times `T` with the alignment of `T`, and what is
//! marked as at alignment 1 has the size it has and that alignment. Everything
//! here comes from one table of scalars ([`Target::scalar`]) and one struct
//! rule ([`struct_layout`]), so a scalar of another size is one new row in
//! that table and nothing else.

use crate::rir::{
    CtorDef, DataDef, DataId, Datum, DeclaredId, FuncId, Lay, LayoutId, Program, StringId, Ty,
    VariantDef, VariantId, VectorTy,
};

/// How deep the leaves of one constructor are looked for inside the structs
/// and arrays it holds. A struct that holds itself is refused before this;
/// the bound keeps the walk off the end of the stack.
const MOST_NESTING: usize = 256;

/// The machine the layout is for. A target names nothing today but its C ABI.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    /// 64 bit ARM, Apple.
    Arm64Apple,
    /// 64 bit x86, Linux.
    X8664Linux,
}

impl Target {
    /// The LLVM target triple.
    pub fn triple(self) -> &'static str {
        match self {
            Target::Arm64Apple => "arm64-apple-macosx",
            Target::X8664Linux => "x86_64-unknown-linux-gnu",
        }
    }

    /// The constructor of `Target` in the module `std.target` that names this
    /// machine (`lang.md` 6).
    pub fn constructor(self) -> &'static str {
        match self {
            Target::Arm64Apple => "Arm64Apple",
            Target::X8664Linux => "X86_64Linux",
        }
    }

    /// The target this compiler runs on, or `None` when it is neither of the
    /// two.
    pub fn host() -> Option<Target> {
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            Some(Target::Arm64Apple)
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            Some(Target::X8664Linux)
        } else {
            None
        }
    }

    /// The size and alignment of one scalar, or `None` for a variant, whose
    /// layout needs the program. An integer and a float have their width,
    /// and the alignment of each is its size on both targets (`lang.md` 5).
    /// A vector is its lanes with no space between them, at an alignment of
    /// its size up to 16 bytes, which `malloc` gives on both targets. Every
    /// access of one writes that alignment, which is below LLVM's natural
    /// alignment of a vector of more than 16 bytes, and an access that says
    /// less than the natural alignment is one LLVM lowers as such.
    pub fn scalar(self, ty: Ty) -> Option<SizeAlign> {
        let (arm64_apple, x86_64_linux) = match ty {
            Ty::Vector(vector) => {
                let found = SizeAlign::new(vector.size(), vector.align());
                (found, found)
            }
            Ty::I64 | Ty::F64 => (SizeAlign::new(8, 8), SizeAlign::new(8, 8)),
            Ty::I32 | Ty::F32 => (SizeAlign::new(4, 4), SizeAlign::new(4, 4)),
            Ty::I16 => (SizeAlign::new(2, 2), SizeAlign::new(2, 2)),
            Ty::I8 | Ty::Byte => (SizeAlign::new(1, 1), SizeAlign::new(1, 1)),
            Ty::Ptr => (SizeAlign::new(8, 8), SizeAlign::new(8, 8)),
            Ty::Code => (SizeAlign::new(8, 8), SizeAlign::new(8, 8)),
            Ty::Variant(_) => return None,
        };
        Some(match self {
            Target::Arm64Apple => arm64_apple,
            Target::X8664Linux => x86_64_linux,
        })
    }

    /// True when the machine may do a load after a store that comes later in
    /// the program. Arm does; x86 keeps every load before the stores that
    /// follow it (`lang.md` 5).
    pub fn loads_pass_stores(self) -> bool {
        match self {
            Target::Arm64Apple => true,
            Target::X8664Linux => false,
        }
    }

    /// True when the machine may do a store before a `seq_cst` store that
    /// comes before it in the program. Arm does, where the store that
    /// releases is the one written for the order; on x86 the store is an
    /// exchange, which nothing passes (`lang.md` 4.10 and 5).
    pub fn stores_pass_sequential_stores(self) -> bool {
        match self {
            Target::Arm64Apple => true,
            Target::X8664Linux => false,
        }
    }

    /// True when the machine may do a load after a `seq_cst` load that
    /// comes later in the program. Arm does: its load that acquires orders
    /// what follows it and nothing before it, and a branch on a value read
    /// orders no load after it. On x86 no load passes a load (`lang.md` 4.10
    /// and 5).
    pub fn loads_pass_sequential_loads(self) -> bool {
        match self {
            Target::Arm64Apple => true,
            Target::X8664Linux => false,
        }
    }

    /// One machine word: what the tag of a variant in memory takes.
    pub fn word(self) -> SizeAlign {
        match self {
            Target::Arm64Apple => SizeAlign::new(8, 8),
            Target::X8664Linux => SizeAlign::new(8, 8),
        }
    }
}

/// How many bytes a thing takes and what its address is a multiple of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SizeAlign {
    /// The size in bytes.
    pub size: u64,
    /// The alignment in bytes.
    pub align: u64,
}

impl SizeAlign {
    /// A size and an alignment.
    pub fn new(size: u64, align: u64) -> SizeAlign {
        SizeAlign { size, align }
    }
}

/// A struct in memory: its size, its alignment and where each field sits.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructLayout {
    /// The size in bytes, rounded up to the alignment.
    pub size: u64,
    /// The alignment in bytes: the largest of its fields', or 1.
    pub align: u64,
    /// The offset of each field, in the order the fields are declared.
    pub offsets: Vec<u64>,
}

impl StructLayout {
    /// Its size and alignment together.
    pub fn size_align(&self) -> SizeAlign {
        SizeAlign::new(self.size, self.align)
    }

    /// The offset of one field, or `None` when the struct has no such field.
    pub fn offset(&self, field: u32) -> Option<u64> {
        self.offsets.get(field as usize).copied()
    }
}

/// The niche of what a place holds (`lang.md` 5): the scalar at `at`, of
/// `width` bytes, whose valid values are `lo ..= hi`, a range that may wrap
/// past `2^(8 width)`. The values outside it are never held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Niche {
    /// The offset of the scalar.
    pub at: u64,
    /// Its bytes.
    pub width: u64,
    /// Whether it is an address.
    pub address: bool,
    /// The lowest valid value.
    pub lo: u128,
    /// The highest valid value.
    pub hi: u128,
}

impl Niche {
    /// `2^(8 width)`: how many values the scalar has.
    fn values(&self) -> u128 {
        1u128 << (8 * self.width.min(8))
    }

    /// How many values it leaves out.
    pub fn left_out(&self) -> u128 {
        let all = self.values();
        let span = (self.hi + all - self.lo) % all + 1;
        all - span
    }

    /// The same niche with `count` more values taken, the ones just below
    /// `lo`, counting down and wrapping: `None` where it leaves out fewer.
    fn take(&self, count: u128) -> Option<Niche> {
        if self.left_out() < count {
            return None;
        }
        let all = self.values();
        Some(Niche {
            lo: (self.lo + all - count) % all,
            ..*self
        })
    }

    /// The same niche, `by` bytes further.
    fn moved(&self, by: u64) -> Option<Niche> {
        Some(Niche {
            at: self.at.checked_add(by)?,
            ..*self
        })
    }
}

/// The niche shape of a variant (`lang.md` 5): the constructor held, and its
/// niche with the values the others take, the lowest of them at `lo`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Held {
    /// The constructor that is its record.
    pub ctor: u32,
    /// Where the others are, and which values they are.
    pub niche: Niche,
}

impl Held {
    /// The value the constructor `ctor` is in the niche: the lowest taken
    /// plus its place among the others. `None` for the one held.
    pub fn taken(&self, ctor: u32) -> Option<u128> {
        let place = match ctor.cmp(&self.ctor) {
            std::cmp::Ordering::Less => ctor,
            std::cmp::Ordering::Equal => return None,
            std::cmp::Ordering::Greater => ctor - 1,
        };
        Some((self.niche.lo + u128::from(place)) % self.niche.values())
    }
}

/// A variant in memory (`lang.md` 5). Of the tag shape: the tag, then the
/// payload of one constructor. Of the niche shape: the payload of the
/// constructor held, or the value of another in its niche; both offsets
/// are 0. A variant with no tag ([`crate::rir::VariantDef::untagged`]) is
/// its payload alone, at offset 0.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VariantLayout {
    /// The size in bytes: it covers the largest constructor.
    pub size: u64,
    /// The alignment in bytes.
    pub align: u64,
    /// Where the tag sits. It is 0.
    pub tag_offset: u64,
    /// The bytes of the tag of the tag shape; 0 for the other shapes.
    pub tag_size: u64,
    /// Where the payload starts: the next offset its alignment divides.
    pub payload_offset: u64,
    /// The fields of each constructor as a struct, with the offset of each
    /// of its leaves from the start of the payload, in the order of its
    /// leaves.
    pub ctors: Vec<StructLayout>,
    /// The constructor that holds the address, when the variant is a niche
    /// in registers ([`crate::rir::VariantDef::niche`]).
    pub niche: Option<u32>,
    /// The niche shape, where the variant has it.
    pub held: Option<Held>,
    /// It has no tag, and its tag offset names nothing.
    pub untagged: bool,
}

impl VariantLayout {
    /// Its size and alignment together.
    pub fn size_align(&self) -> SizeAlign {
        SizeAlign::new(self.size, self.align)
    }

    /// Its niche (`lang.md` 5): of the tag shape its tag, of the niche shape
    /// its scalar with the values taken, and none with no tag.
    pub fn free(&self) -> Option<Niche> {
        if let Some(held) = self.held {
            return Some(held.niche);
        }
        if self.untagged || self.tag_size == 0 {
            return None;
        }
        Some(Niche {
            at: self.tag_offset,
            width: self.tag_size,
            address: false,
            lo: 0,
            hi: u128::try_from(self.ctors.len().saturating_sub(1)).unwrap_or(u128::MAX),
        })
    }

    /// The payload of one constructor, or `None` when the variant has no such
    /// constructor.
    pub fn ctor(&self, number: u32) -> Option<&StructLayout> {
        self.ctors.get(number as usize)
    }
}

/// Why a program has no layout.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LayoutError {
    /// A struct layout holds itself by value, straight or through another.
    LayoutCycle {
        /// Which layout.
        id: LayoutId,
        /// What it is called.
        name: String,
    },
    /// A variant holds itself by value, straight or through another.
    VariantCycle {
        /// Which variant.
        id: VariantId,
        /// What it is called.
        name: String,
    },
    /// A layout id no definition has.
    UnknownLayout(LayoutId),
    /// A variant id no definition has.
    UnknownVariant(VariantId),
    /// A type the target has no row for. Only a new scalar can cause it.
    NoScalar(Ty),
    /// A size or an offset does not fit in a machine word.
    Overflow,
}

impl std::fmt::Display for LayoutError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LayoutError::LayoutCycle { name, .. } => {
                write!(out, "the layout `{name}` holds itself by value")
            }
            LayoutError::VariantCycle { name, .. } => {
                write!(out, "the variant `{name}` holds itself by value")
            }
            LayoutError::UnknownLayout(id) => {
                write!(out, "no layout has the id {}", id.index())
            }
            LayoutError::UnknownVariant(id) => {
                write!(out, "no variant has the id {}", id.index())
            }
            LayoutError::NoScalar(ty) => {
                write!(out, "the target has no size for the type {ty:?}")
            }
            LayoutError::Overflow => {
                write!(out, "the size does not fit in a machine word")
            }
        }
    }
}

/// Lays out fields as the C compiler of the target does: each field at the
/// next offset its alignment divides, the size rounded up to the largest
/// alignment. With no field the size is 0 and the alignment 1.
pub fn struct_layout(fields: &[SizeAlign]) -> Result<StructLayout, LayoutError> {
    let mut size = 0u64;
    let mut align = 1u64;
    let mut offsets = Vec::with_capacity(fields.len());
    for field in fields {
        // An alignment of zero divides nothing; reading it as 1 keeps this
        // function total for a caller that builds a `SizeAlign` by hand.
        let field_align = field.align.max(1);
        align = align.max(field_align);
        let offset = round_up(size, field_align)?;
        offsets.push(offset);
        size = offset
            .checked_add(field.size)
            .ok_or(LayoutError::Overflow)?;
    }
    Ok(StructLayout {
        size: round_up(size, align)?,
        align,
        offsets,
    })
}

/// The next multiple of `align` at or above `value`.
fn round_up(value: u64, align: u64) -> Result<u64, LayoutError> {
    let align = align.max(1);
    let bumped = value.checked_add(align - 1).ok_or(LayoutError::Overflow)?;
    Ok(bumped - bumped % align)
}

/// The size, the alignment and the offsets of everything one program puts in
/// memory, on one target. It is computed once and then only read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Layouts {
    target: Target,
    /// By the index of a `LayoutId`.
    layouts: Vec<SizeAlign>,
    /// By the index of a `LayoutId`. Every id names a struct.
    structs: Vec<Option<StructLayout>>,
    /// By the index of a `VariantId`.
    variants: Vec<VariantLayout>,
}

impl Layouts {
    /// Lays out every layout and every variant of a program. A layout or a
    /// variant that holds itself by value, or a size that does not fit, is a
    /// `LayoutError`.
    pub fn new(program: &Program, target: Target) -> Result<Layouts, LayoutError> {
        Walk::new(program, target)?.run()
    }

    /// The target these layouts are for.
    pub fn target(&self) -> Target {
        self.target
    }

    /// The size and alignment of a runtime type, or `None` when it names a
    /// variant this program does not have.
    pub fn of_ty(&self, ty: Ty) -> Option<SizeAlign> {
        match ty {
            Ty::Variant(id) => self.of_variant(id).map(VariantLayout::size_align),
            scalar => self.target.scalar(scalar),
        }
    }

    /// The size and alignment of a struct layout, or `None` when no layout has
    /// that id.
    pub fn of_layout(&self, id: LayoutId) -> Option<SizeAlign> {
        self.layouts.get(id.index() as usize).copied()
    }

    /// The size and alignment of what a place in memory holds. An array is its
    /// element as many times as it has elements, with the element's alignment;
    /// one whose size does not fit in a machine word has none. What is at
    /// alignment 1 has the size it has, and that alignment.
    pub fn of_lay(&self, lay: impl std::borrow::Borrow<Lay>) -> Option<SizeAlign> {
        let lay = lay.borrow();
        let (inner, times) = lay.innermost();
        let one = match inner {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => self.of_ty(*ty)?,
            Lay::Struct(id) => self.of_layout(*id)?,
            Lay::Array { .. } | Lay::Unaligned(_) => return None,
        };
        let align = if lay.is_unaligned() { 1 } else { one.align };
        Some(SizeAlign::new(one.size.checked_mul(times?)?, align))
    }

    /// The fields of a struct layout, or `None` when no layout has that id.
    pub fn of_struct(&self, id: LayoutId) -> Option<&StructLayout> {
        self.structs.get(id.index() as usize)?.as_ref()
    }

    /// A variant in memory, or `None` when no variant has that id.
    pub fn of_variant(&self, id: VariantId) -> Option<&VariantLayout> {
        self.variants.get(id.index() as usize)
    }
}

/// The size and alignment of what a place of `lay` holds in `program`. Only
/// the structs and variants `lay` holds by value are laid out, so a part of
/// the program that has no layout does not count against it. A size that
/// does not fit in a machine word is `Overflow`.
pub fn lay_alone(program: &Program, target: Target, lay: &Lay) -> Result<SizeAlign, LayoutError> {
    let mut walk = Walk::new(program, target)?;
    let (inner, times) = lay.innermost();
    let one = match inner {
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => {
            if let Ty::Variant(id) = ty {
                walk.visit(variant_node(*id, walk.layout_count))?;
            }
            walk.of_ty(*ty)?
        }
        Lay::Struct(id) => {
            walk.visit(id.index() as usize)?;
            walk.laid_out_layout(*id)?
        }
        // `innermost` never stops at an array.
        Lay::Array { .. } | Lay::Unaligned(_) => return Err(LayoutError::Overflow),
    };
    let size = times
        .and_then(|times| one.size.checked_mul(times))
        .ok_or(LayoutError::Overflow)?;
    let align = if lay.is_unaligned() { 1 } else { one.align };
    Ok(SizeAlign::new(size, align))
}

/// Where the field `field` of the struct `id` sits, in bytes from its start
/// (`lang.md` 5). `Ok(None)` when the struct has no such field. Only the
/// structs and variants it holds by value are laid out.
pub fn field_offset(
    program: &Program,
    target: Target,
    id: LayoutId,
    field: u32,
) -> Result<Option<u64>, LayoutError> {
    let mut walk = Walk::new(program, target)?;
    walk.visit(id.index() as usize)?;
    Ok(walk
        .structs
        .get(id.index() as usize)
        .and_then(Option::as_ref)
        .and_then(|laid| laid.offset(field)))
}

/// Where a field of the constructor `ctor` of the variant `id` sits in a
/// place of that variant, in bytes from its start: the offset where the
/// payloads start, after the tag, plus the offset of the field in the struct
/// of its constructor (`lang.md` 2.10 and 5). The field is numbered among
/// those the constructor holds in memory, one for each of its layouts, or
/// one for each leaf where it lists none; `None` asks for the start of the
/// struct, where a field of no byte is. `Ok(None)` when the variant has no
/// such constructor or field. Only the structs and variants the variant
/// holds by value are laid out.
pub fn arm_offset(
    program: &Program,
    target: Target,
    id: VariantId,
    ctor: u32,
    field: Option<u32>,
) -> Result<Option<u64>, LayoutError> {
    let mut walk = Walk::new(program, target)?;
    walk.visit(variant_node(id, walk.layout_count))?;
    let laid = walk
        .variants
        .get(id.index() as usize)
        .and_then(Option::as_ref)
        .ok_or(LayoutError::UnknownVariant(id))?;
    let def = program.variant(id).ok_or(LayoutError::UnknownVariant(id))?;
    let (Some(one), Some(payload)) = (def.ctor(ctor), laid.ctor(ctor)) else {
        return Ok(None);
    };
    let Some(field) = field else {
        return Ok(Some(laid.payload_offset));
    };
    // The struct of a constructor keeps the offset of each leaf, and a
    // field that is a struct or an array holds several: the offsets of its
    // fields are those of the struct of their layouts, as `ctor_payloads`
    // lays it out.
    let inside = match &one.memory {
        Some(lays) => {
            let mut sizes = Vec::with_capacity(lays.len());
            for lay in lays {
                sizes.push(walk.of_field(lay)?);
            }
            struct_layout(&sizes)?.offset(field)
        }
        None => payload.offset(field),
    };
    match inside {
        Some(inside) => laid
            .payload_offset
            .checked_add(inside)
            .map(Some)
            .ok_or(LayoutError::Overflow),
        None => Ok(None),
    }
}

/// One scalar of a constant as it sits in read-only static data.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Scalar {
    /// A machine word: a number, or the tag of a variant.
    Word(u64),
    /// An integer of another width, as its bits.
    Int(Ty, u64),
    /// A vector, as the bits of each lane, lane 0 first.
    Vector(VectorTy, Vec<u64>),
    /// The null address.
    Null,
    /// The address of a string constant.
    String(StringId),
    /// The address of another constant.
    Data(DataId),
    /// The address of a function.
    Code(FuncId),
    /// The address the linker gives a declared value.
    Declared(DeclaredId),
    /// An address inside another constant, that many bytes from its start.
    DataAt(DataId, u64),
    /// An address that many bytes from the one the linker gives a declared
    /// value.
    DeclaredAt(DeclaredId, u64),
}

impl Scalar {
    /// A number of `width` bytes: a word, or an integer of a narrower
    /// width. `None` for a width no integer has.
    pub fn number(width: u64, value: u64) -> Option<Scalar> {
        match width {
            8 => Some(Scalar::Word(value)),
            _ => Some(Scalar::Int(
                Ty::of_bits(u32::try_from(width).ok()?.checked_mul(8)?)?,
                value,
            )),
        }
    }

    /// The runtime type the scalar is held at.
    pub fn ty(&self) -> Ty {
        match self {
            Scalar::Word(_) => Ty::I64,
            Scalar::Int(ty, _) => *ty,
            Scalar::Vector(ty, _) => Ty::Vector(*ty),
            Scalar::Null
            | Scalar::String(_)
            | Scalar::Data(_)
            | Scalar::Declared(_)
            | Scalar::DataAt(..)
            | Scalar::DeclaredAt(..) => Ty::Ptr,
            Scalar::Code(_) => Ty::Code,
        }
    }
}

impl Layouts {
    /// Where each of the first leaves of a place sits, in bytes from its
    /// start, with the type of the leaf, in the order of the leaves and no
    /// more than `most` of them. `None` when the place names a struct the
    /// program does not have or one that holds itself.
    pub fn leaf_offsets(
        &self,
        program: &Program,
        lay: &Lay,
        most: usize,
    ) -> Option<Vec<(u64, Ty)>> {
        let places = self.leaf_places(program, lay, most)?;
        places
            .into_iter()
            .map(|(at, leaf)| Some((at, leaf.leaf()?)))
            .collect()
    }

    /// The same as [`Layouts::leaf_offsets`], each leaf with its bound: a
    /// `Lay::Leaf`, or a `Lay::Bounded` where proofs bound it (`lang.md` 5).
    pub fn leaf_places<'p>(
        &self,
        program: &'p Program,
        lay: &'p Lay,
        most: usize,
    ) -> Option<Vec<(u64, &'p Lay)>> {
        /// What the walk still has to read, and where it starts.
        enum Work<'a> {
            One(&'a Lay, u64),
            Many(&'a Lay, u64, u64),
        }
        let counts = program.leaf_counts();
        program.leaf_count(&counts, lay)?;
        let mut out = Vec::new();
        let mut work = vec![Work::One(lay, 0)];
        while let Some(top) = work.pop() {
            if out.len() >= most {
                break;
            }
            match top {
                Work::One(leaf @ (Lay::Leaf(_) | Lay::Bounded { .. }), at) => out.push((at, leaf)),
                Work::One(Lay::Struct(id), at) => {
                    let def = program.layout(*id)?;
                    let offsets = &self.of_struct(*id)?.offsets;
                    for (field, offset) in def.fields.iter().zip(offsets).rev() {
                        work.push(Work::One(field, at.checked_add(*offset)?));
                    }
                }
                Work::One(Lay::Array { of, count }, at) => work.push(Work::Many(of, *count, at)),
                Work::One(Lay::Unaligned(of), at) => work.push(Work::One(of, at)),
                // An element with no leaf is not walked, however many there
                // are.
                Work::Many(of, left, at) => {
                    if left > 0 && program.leaf_count(&counts, of)? > 0 {
                        let size = self.of_lay(of)?.size;
                        work.push(Work::Many(of, left - 1, at.checked_add(size)?));
                        work.push(Work::One(of, at));
                    }
                }
            }
        }
        Some(out)
    }

    /// The symbol and the offset in bytes an address inside static memory
    /// is: each field adds its offset in its struct, and each element its
    /// index times the size of one (`lang.md` 2.15 and 5). `None` when it
    /// starts at no symbol, or names a struct or a field the program does
    /// not have.
    pub fn static_address(&self, datum: &Datum) -> Option<Scalar> {
        let mut by = 0u64;
        let mut at = datum;
        loop {
            at = match at {
                Datum::Field { base, of, field } => {
                    by = by.checked_add(self.of_struct(*of)?.offset(*field)?)?;
                    base
                }
                Datum::Elem { base, of, index } => {
                    by = by.checked_add(self.of_lay(of)?.size.checked_mul(*index)?)?;
                    base
                }
                Datum::Data(id) => {
                    return Some(match by {
                        0 => Scalar::Data(*id),
                        _ => Scalar::DataAt(*id, by),
                    });
                }
                Datum::Declared(id) => {
                    return Some(match by {
                        0 => Scalar::Declared(*id),
                        _ => Scalar::DeclaredAt(*id, by),
                    });
                }
                _ => return None,
            };
        }
    }

    /// The scalars a constant puts in memory, each with its offset in bytes
    /// from the start of the constant, in the order of the offsets. A
    /// variant is its tag word and then the leaves of its constructor, one
    /// with no tag those leaves alone, and a niche the one address or null
    /// (`lang.md` 5); the bytes between two scalars are zero. `None` when
    /// the constant is not one the verifier accepts.
    pub fn data_scalars(&self, program: &Program, def: &DataDef) -> Option<Vec<(u64, Scalar)>> {
        let places = self.leaf_offsets(program, &def.lay, def.leaves.len())?;
        if places.len() != def.leaves.len() {
            return None;
        }
        let mut out = Vec::with_capacity(places.len());
        // The values of a leaf still to be placed, the last one first.
        let mut todo: Vec<(u64, &Datum)> = Vec::new();
        for ((at, _), datum) in places.iter().zip(&def.leaves) {
            todo.push((*at, datum));
            while let Some((at, datum)) = todo.pop() {
                let (variant, ctor, fields) = match datum {
                    Datum::I64(word) => {
                        out.push((at, Scalar::Word(*word)));
                        continue;
                    }
                    Datum::Int { ty, bits } => {
                        out.push((at, Scalar::Int(*ty, *bits)));
                        continue;
                    }
                    Datum::Vector { ty, lanes } => {
                        out.push((at, Scalar::Vector(*ty, lanes.clone())));
                        continue;
                    }
                    Datum::Null => {
                        out.push((at, Scalar::Null));
                        continue;
                    }
                    Datum::String(id) => {
                        out.push((at, Scalar::String(*id)));
                        continue;
                    }
                    Datum::Data(id) => {
                        out.push((at, Scalar::Data(*id)));
                        continue;
                    }
                    Datum::Code(id) => {
                        out.push((at, Scalar::Code(*id)));
                        continue;
                    }
                    Datum::Declared(_) | Datum::Field { .. } | Datum::Elem { .. } => {
                        out.push((at, self.static_address(datum)?));
                        continue;
                    }
                    Datum::Make {
                        variant,
                        ctor,
                        fields,
                    } => (*variant, *ctor, fields),
                };
                let layout = self.of_variant(variant)?;
                if let Some(niche) = layout.niche {
                    // The address, or null for the constructor with none.
                    match fields.first() {
                        Some(address) if ctor == niche => todo.push((at, address)),
                        _ => out.push((at, Scalar::Null)),
                    }
                    continue;
                }
                // Another constructor than the one held is a value the niche
                // of that one leaves out, and nothing else; the tag shape
                // writes the number of the constructor in a tag of its own
                // width (`lang.md` 5).
                match layout.held {
                    Some(held) => {
                        if let Some(value) = held.taken(ctor) {
                            let value = u64::try_from(value).ok()?;
                            out.push((
                                at.checked_add(held.niche.at)?,
                                Scalar::number(held.niche.width, value)?,
                            ));
                            continue;
                        }
                    }
                    None if !layout.untagged => out.push((
                        at.checked_add(layout.tag_offset)?,
                        Scalar::number(layout.tag_size, u64::from(ctor))?,
                    )),
                    None => {}
                }
                let offsets = &layout.ctor(ctor)?.offsets;
                if offsets.len() != fields.len() {
                    return None;
                }
                let payload = at.checked_add(layout.payload_offset)?;
                for (field, offset) in fields.iter().zip(offsets).rev() {
                    todo.push((payload.checked_add(*offset)?, field));
                }
            }
        }
        Some(out)
    }
}

/// What the walk has done to one node.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Colour {
    /// Not seen.
    White,
    /// On the stack: reaching it again is a cycle.
    Grey,
    /// Laid out.
    Black,
}

/// The depth first walk that lays a whole program out. A node is a layout or a
/// variant, and its children are what it holds by value. The stack is its own,
/// so a program that holds itself gives an error and never a crash.
struct Walk<'a> {
    program: &'a Program,
    target: Target,
    /// How many nodes are layouts. A node below it is a layout, by index; a
    /// node at or above it is a variant, by the difference.
    layout_count: usize,
    /// The children of each node, by node number.
    children: Vec<Vec<usize>>,
    colours: Vec<Colour>,
    layouts: Vec<Option<SizeAlign>>,
    structs: Vec<Option<StructLayout>>,
    variants: Vec<Option<VariantLayout>>,
}

impl<'a> Walk<'a> {
    /// Reads the program and finds the children of every node. An id no
    /// definition has is an error here.
    fn new(program: &'a Program, target: Target) -> Result<Walk<'a>, LayoutError> {
        let layout_count = program.layouts.len();
        let variant_count = program.variants.len();
        let mut children = Vec::with_capacity(layout_count + variant_count);
        for layout in &program.layouts {
            let mut kids = Vec::new();
            for field in &layout.fields {
                // An array holds what its element holds, as many times as it
                // likes: the element is laid out first.
                match field.innermost().0 {
                    // A variant is a value of its own, laid out before the
                    // struct that holds it.
                    Lay::Leaf(Ty::Variant(id)) => kids.push(variant_node(*id, layout_count)),
                    Lay::Leaf(_) | Lay::Bounded { .. } | Lay::Array { .. } | Lay::Unaligned(_) => {}
                    Lay::Struct(id) => {
                        let index = id.index() as usize;
                        if index >= layout_count {
                            return Err(LayoutError::UnknownLayout(*id));
                        }
                        kids.push(index);
                    }
                }
            }
            children.push(kids);
        }
        for variant in &program.variants {
            let mut kids = Vec::new();
            for ctor in &variant.ctors {
                for field in &ctor.fields {
                    if let Ty::Variant(id) = field {
                        kids.push(variant_node(*id, layout_count));
                    }
                }
                // A struct a constructor holds in memory is laid out before
                // the variant, as one a struct holds is.
                for lay in ctor.memory.iter().flatten() {
                    if let Lay::Struct(id) = lay.innermost().0 {
                        let index = id.index() as usize;
                        if index >= layout_count {
                            return Err(LayoutError::UnknownLayout(*id));
                        }
                        kids.push(index);
                    }
                }
            }
            children.push(kids);
        }
        // A child that points past the end names nothing. It is checked here
        // so that the walk itself only ever reads what exists.
        for kids in &children {
            for &kid in kids {
                if kid >= layout_count + variant_count {
                    return Err(LayoutError::UnknownVariant(variant_id(kid - layout_count)));
                }
            }
        }
        Ok(Walk {
            program,
            target,
            layout_count,
            children,
            colours: vec![Colour::White; layout_count + variant_count],
            layouts: vec![None; layout_count],
            structs: vec![None; layout_count],
            variants: vec![None; variant_count],
        })
    }

    /// Lays every node out and gives the result.
    fn run(mut self) -> Result<Layouts, LayoutError> {
        for node in 0..self.colours.len() {
            self.visit(node)?;
        }
        let mut layouts = Vec::with_capacity(self.layout_count);
        for (index, found) in self.layouts.iter().enumerate() {
            // Every node is black by now, so each of these is filled in.
            let found = found.ok_or_else(|| LayoutError::UnknownLayout(layout_id(index)))?;
            layouts.push(found);
        }
        let mut variants = Vec::with_capacity(self.variants.len());
        for (index, found) in self.variants.iter().enumerate() {
            let found = found
                .clone()
                .ok_or_else(|| LayoutError::UnknownVariant(variant_id(index)))?;
            variants.push(found);
        }
        Ok(Layouts {
            target: self.target,
            layouts,
            structs: self.structs,
            variants,
        })
    }

    /// Lays out one node and everything below it, deepest first.
    fn visit(&mut self, root: usize) -> Result<(), LayoutError> {
        if self.colour(root) == Colour::Black {
            return Ok(());
        }
        self.paint(root, Colour::Grey);
        let mut stack = vec![(root, 0usize)];
        while let Some(&(node, next)) = stack.last() {
            let kid = self.children.get(node).and_then(|kids| kids.get(next));
            match kid {
                Some(&kid) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 = next + 1;
                    }
                    match self.colour(kid) {
                        Colour::Black => {}
                        Colour::Grey => return Err(self.cycle(kid)),
                        Colour::White => {
                            self.paint(kid, Colour::Grey);
                            stack.push((kid, 0));
                        }
                    }
                }
                None => {
                    self.lay_out(node)?;
                    self.paint(node, Colour::Black);
                    stack.pop();
                }
            }
        }
        Ok(())
    }

    /// Lays out one node, whose children are all laid out already.
    fn lay_out(&mut self, node: usize) -> Result<(), LayoutError> {
        match self.split(node) {
            Ok(index) => self.lay_out_layout(index),
            Err(index) => self.lay_out_variant(index),
        }
    }

    /// Lays out one struct: its fields, in order.
    fn lay_out_layout(&mut self, index: usize) -> Result<(), LayoutError> {
        let id = layout_id(index);
        let layout = self
            .program
            .layouts
            .get(index)
            .ok_or(LayoutError::UnknownLayout(id))?;
        let mut sizes = Vec::with_capacity(layout.fields.len());
        for field in &layout.fields {
            sizes.push(self.of_field(field)?);
        }
        let found = struct_layout(&sizes)?;
        self.put_layout(index, found.size_align(), Some(found))
    }

    /// Lays out one variant (`lang.md` 5): with no tag, the largest payload
    /// at offset 0; with a tag, the niche shape where it applies, which is
    /// always the smaller, and the tag shape everywhere else and wherever
    /// its type fixes the width of the tag with `#[tagged(W)]`.
    fn lay_out_variant(&mut self, index: usize) -> Result<(), LayoutError> {
        let id = variant_id(index);
        let def = self
            .program
            .variants
            .get(index)
            .ok_or(LayoutError::UnknownVariant(id))?;
        let ctors = self.ctor_payloads(&def.ctors)?;
        let mut payload_align = 1u64;
        let mut payload_size = 0u64;
        for ctor in &ctors {
            payload_align = payload_align.max(ctor.align);
            payload_size = payload_size.max(ctor.size);
        }
        let found = if def.untagged {
            // With no tag the payload is the whole of it, at offset 0.
            VariantLayout {
                size: round_up(payload_size, payload_align)?,
                align: payload_align,
                tag_offset: 0,
                tag_size: 0,
                payload_offset: 0,
                ctors,
                niche: None,
                held: None,
                untagged: true,
            }
        } else if let Some(width) = def.tagged {
            let payload = (payload_size, payload_align);
            self.tag_shape(def, ctors, u64::from(width), payload)?
        } else {
            // The niche shape is the smaller wherever it applies.
            match self.niche_shape(def, &ctors, payload_align)? {
                Some(niche) => niche,
                None => {
                    let last = u64::try_from(ctors.len().saturating_sub(1)).unwrap_or(u64::MAX);
                    let smallest = [1u64, 2, 4]
                        .into_iter()
                        .find(|bytes| u128::from(last) < 1u128 << (8 * bytes))
                        .unwrap_or(8);
                    let payload = (payload_size, payload_align);
                    self.tag_shape(def, ctors, smallest, payload)?
                }
            }
        };
        match self.variants.get_mut(index) {
            Some(slot) => {
                *slot = Some(found);
                Ok(())
            }
            None => Err(LayoutError::UnknownVariant(id)),
        }
    }

    /// The tag shape: a tag of `width` bytes, which is the smallest of 1, 2,
    /// 4 and 8 that holds the number of the last constructor, or the width
    /// its type fixes, and every payload at the first offset after it that
    /// their largest alignment divides. A variant whose constructors have no
    /// field is the tag alone. The variant of the same constructors with no
    /// field has the same tag, so a load or a store of it reads or writes
    /// the tag of this one.
    fn tag_shape(
        &self,
        def: &VariantDef,
        ctors: Vec<StructLayout>,
        width: u64,
        (payload_size, payload_align): (u64, u64),
    ) -> Result<VariantLayout, LayoutError> {
        let fieldless = def
            .ctors
            .iter()
            .all(|ctor| ctor.fields.is_empty() && ctor.memory.as_ref().is_none_or(Vec::is_empty));
        let (tag_size, payload_offset, size, align) = if fieldless {
            (width, width, width, width)
        } else {
            let start = round_up(width, payload_align)?;
            let align = width.max(payload_align);
            let end = start
                .checked_add(payload_size)
                .ok_or(LayoutError::Overflow)?;
            (width, start, round_up(end, align)?, align)
        };
        Ok(VariantLayout {
            size,
            align,
            tag_offset: 0,
            tag_size,
            payload_offset,
            ctors,
            niche: def.niche(),
            held: None,
            untagged: false,
        })
    }

    /// The niche shape, where every payload but one has no byte and that
    /// one's niche leaves out a value for each other: the payload of that one
    /// at offset 0, at the largest alignment of the payloads. `None` where it
    /// does not apply.
    fn niche_shape(
        &self,
        def: &VariantDef,
        ctors: &[StructLayout],
        payload_align: u64,
    ) -> Result<Option<VariantLayout>, LayoutError> {
        let mut sized = ctors.iter().enumerate().filter(|(_, ctor)| ctor.size > 0);
        let (Some((held, payload)), None) = (sized.next(), sized.next()) else {
            return Ok(None);
        };
        let Some(ctor) = def.ctors.get(held) else {
            return Ok(None);
        };
        let others = u128::try_from(ctors.len().saturating_sub(1)).unwrap_or(u128::MAX);
        let Some(niche) = self.ctor_niche(ctor)?.and_then(|niche| niche.take(others)) else {
            return Ok(None);
        };
        Ok(Some(VariantLayout {
            size: round_up(payload.size, payload_align)?,
            align: payload_align,
            tag_offset: 0,
            tag_size: 0,
            payload_offset: 0,
            ctors: ctors.to_vec(),
            niche: def.niche(),
            held: Some(Held {
                ctor: u32::try_from(held).map_err(|_| LayoutError::Overflow)?,
                niche,
            }),
            untagged: false,
        }))
    }

    /// The niche of the payload of a constructor: the niche of its field that
    /// leaves out the most values, the first of those.
    fn ctor_niche(&self, ctor: &CtorDef) -> Result<Option<Niche>, LayoutError> {
        let lays: Vec<Lay> = match &ctor.memory {
            Some(lays) => lays.clone(),
            None => ctor.fields.iter().map(|ty| Lay::Leaf(*ty)).collect(),
        };
        let mut sizes = Vec::with_capacity(lays.len());
        for lay in &lays {
            sizes.push(self.of_field(lay)?);
        }
        let offsets = struct_layout(&sizes)?.offsets;
        self.best_niche(lays.iter().zip(offsets), 0)
    }

    /// The niche among fields at their offsets that leaves out the most
    /// values, the first of those.
    fn best_niche<'b>(
        &self,
        fields: impl Iterator<Item = (&'b Lay, u64)>,
        rec: usize,
    ) -> Result<Option<Niche>, LayoutError> {
        let mut best: Option<Niche> = None;
        for (lay, at) in fields {
            if let Some(here) = self.niche_of(lay, at, rec)?
                && best.is_none_or(|best| here.left_out() > best.left_out())
            {
                best = Some(here);
            }
        }
        Ok(best)
    }

    /// The niche of what a place of `lay` at `base` holds (`lang.md` 5): an
    /// address is never 0, a bounded integer holds only its bound, a variant
    /// has its own, a struct the best of its fields, and what is at
    /// alignment 1 that of what it holds. An array, any other integer, a
    /// byte and a code address have none.
    fn niche_of(&self, lay: &Lay, base: u64, rec: usize) -> Result<Option<Niche>, LayoutError> {
        if rec >= MOST_NESTING {
            return Err(LayoutError::Overflow);
        }
        let next = rec.saturating_add(1);
        Ok(match lay {
            Lay::Leaf(Ty::Ptr) => {
                let width = self.of_ty(Ty::Ptr)?.size;
                let all = 1u128 << (8 * width.min(8));
                Some(Niche {
                    at: base,
                    width,
                    address: true,
                    lo: 1,
                    hi: all - 1,
                })
            }
            Lay::Leaf(Ty::Variant(id)) => self
                .variants
                .get(id.index() as usize)
                .and_then(Option::as_ref)
                .ok_or(LayoutError::UnknownVariant(*id))?
                .free()
                .and_then(|niche| niche.moved(base)),
            // Proofs beside the integer leave it `lo ..= hi`, and the values
            // past those are its niche (`lang.md` 5).
            Lay::Bounded { of, lo, hi } => Some(Niche {
                at: base,
                width: self.of_ty(*of)?.size,
                address: false,
                lo: *lo,
                hi: *hi,
            }),
            Lay::Leaf(_) | Lay::Array { .. } => None,
            Lay::Unaligned(of) => self.niche_of(of, base, next)?,
            Lay::Struct(id) => {
                let def = self
                    .program
                    .layout(*id)
                    .ok_or(LayoutError::UnknownLayout(*id))?;
                let laid = self
                    .structs
                    .get(id.index() as usize)
                    .and_then(Option::as_ref)
                    .ok_or(LayoutError::UnknownLayout(*id))?;
                let mut at = Vec::with_capacity(laid.offsets.len());
                for offset in &laid.offsets {
                    at.push(base.checked_add(*offset).ok_or(LayoutError::Overflow)?);
                }
                self.best_niche(def.fields.iter().zip(at), next)?
            }
        })
    }

    /// The payload of each constructor: its fields as a struct of their own
    /// (`lang.md` 5), with the offset of each of its leaves. A field that is
    /// a record keeps the record's own layout, padding and all, so a leaf
    /// after it sits where the struct of the constructor puts it and not
    /// right after the record's last leaf.
    fn ctor_payloads(&self, ctors: &[CtorDef]) -> Result<Vec<StructLayout>, LayoutError> {
        let mut found = Vec::with_capacity(ctors.len());
        for ctor in ctors {
            let Some(lays) = &ctor.memory else {
                let mut sizes = Vec::with_capacity(ctor.fields.len());
                for field in &ctor.fields {
                    sizes.push(self.of_ty(*field)?);
                }
                found.push(struct_layout(&sizes)?);
                continue;
            };
            let mut sizes = Vec::with_capacity(lays.len());
            for lay in lays {
                sizes.push(self.of_field(lay)?);
            }
            let fields = struct_layout(&sizes)?;
            let mut offsets = Vec::with_capacity(ctor.fields.len());
            for (lay, at) in lays.iter().zip(&fields.offsets) {
                self.leaf_offsets_into(lay, *at, &mut offsets, 0)?;
            }
            found.push(StructLayout {
                size: fields.size,
                align: fields.align,
                offsets,
            });
        }
        Ok(found)
    }

    /// The size and alignment of one field of a struct or a constructor,
    /// whose structs and variants are laid out already.
    fn of_field(&self, field: &Lay) -> Result<SizeAlign, LayoutError> {
        let (inner, times) = field.innermost();
        let one = match inner {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => self.of_ty(*ty)?,
            Lay::Struct(id) => self.laid_out_layout(*id)?,
            // `innermost` never stops at an array.
            Lay::Array { .. } | Lay::Unaligned(_) => return Err(LayoutError::Overflow),
        };
        let size = times
            .and_then(|times| one.size.checked_mul(times))
            .ok_or(LayoutError::Overflow)?;
        // A field at alignment 1 sits right after the one before it.
        let align = if field.is_unaligned() { 1 } else { one.align };
        Ok(SizeAlign::new(size, align))
    }

    /// The offset of each leaf of what a place of `lay` at `base` holds, in
    /// order, its structs laid out already. An element with no leaf adds
    /// none.
    fn leaf_offsets_into(
        &self,
        lay: &Lay,
        base: u64,
        out: &mut Vec<u64>,
        rec: usize,
    ) -> Result<(), LayoutError> {
        if rec >= MOST_NESTING {
            return Err(LayoutError::Overflow);
        }
        let next = rec.saturating_add(1);
        match lay {
            Lay::Leaf(_) | Lay::Bounded { .. } => out.push(base),
            Lay::Unaligned(of) => self.leaf_offsets_into(of, base, out, next)?,
            Lay::Struct(id) => {
                let def = self
                    .program
                    .layout(*id)
                    .ok_or(LayoutError::UnknownLayout(*id))?;
                let laid = self
                    .structs
                    .get(id.index() as usize)
                    .and_then(Option::as_ref)
                    .ok_or(LayoutError::UnknownLayout(*id))?;
                for (field, at) in def.fields.iter().zip(&laid.offsets) {
                    let at = base.checked_add(*at).ok_or(LayoutError::Overflow)?;
                    self.leaf_offsets_into(field, at, out, next)?;
                }
            }
            Lay::Array { of, count } => {
                let size = self.of_field(of)?.size;
                let mut one = Vec::new();
                self.leaf_offsets_into(of, 0, &mut one, next)?;
                if one.is_empty() {
                    return Ok(());
                }
                for index in 0..*count {
                    let start = size
                        .checked_mul(index)
                        .and_then(|at| at.checked_add(base))
                        .ok_or(LayoutError::Overflow)?;
                    for at in &one {
                        out.push(start.checked_add(*at).ok_or(LayoutError::Overflow)?);
                    }
                }
            }
        }
        Ok(())
    }

    /// The size and alignment of a type whose variants are laid out already.
    fn of_ty(&self, ty: Ty) -> Result<SizeAlign, LayoutError> {
        match ty {
            Ty::Variant(id) => {
                let index = id.index() as usize;
                let found = self
                    .variants
                    .get(index)
                    .and_then(Option::as_ref)
                    // The walk paints every child black first, so a variant
                    // read here is laid out; this keeps the function total.
                    .ok_or(LayoutError::UnknownVariant(id))?;
                Ok(found.size_align())
            }
            scalar => self
                .target
                .scalar(scalar)
                .ok_or(LayoutError::NoScalar(scalar)),
        }
    }

    /// The size and alignment of a layout that is laid out already.
    fn laid_out_layout(&self, id: LayoutId) -> Result<SizeAlign, LayoutError> {
        self.layouts
            .get(id.index() as usize)
            .and_then(|found| *found)
            .ok_or(LayoutError::UnknownLayout(id))
    }

    /// Stores what one layout came out as.
    fn put_layout(
        &mut self,
        index: usize,
        size: SizeAlign,
        fields: Option<StructLayout>,
    ) -> Result<(), LayoutError> {
        let id = layout_id(index);
        let slot = self
            .layouts
            .get_mut(index)
            .ok_or(LayoutError::UnknownLayout(id))?;
        *slot = Some(size);
        let slot = self
            .structs
            .get_mut(index)
            .ok_or(LayoutError::UnknownLayout(id))?;
        *slot = fields;
        Ok(())
    }

    /// The error for a node the walk met a second time on its own stack.
    fn cycle(&self, node: usize) -> LayoutError {
        match self.split(node) {
            Ok(index) => LayoutError::LayoutCycle {
                id: layout_id(index),
                name: match self.program.layouts.get(index) {
                    Some(def) => def.name.clone(),
                    None => format!("layout {index}"),
                },
            },
            Err(index) => LayoutError::VariantCycle {
                id: variant_id(index),
                name: match self.program.variants.get(index) {
                    Some(def) => def.name.clone(),
                    None => format!("variant {index}"),
                },
            },
        }
    }

    /// A node number as a layout index, or as a variant index.
    fn split(&self, node: usize) -> Result<usize, usize> {
        match node.checked_sub(self.layout_count) {
            None => Ok(node),
            Some(index) => Err(index),
        }
    }

    fn colour(&self, node: usize) -> Colour {
        match self.colours.get(node) {
            Some(colour) => *colour,
            // A node number always comes from the vectors above.
            None => Colour::Black,
        }
    }

    fn paint(&mut self, node: usize, colour: Colour) {
        if let Some(slot) = self.colours.get_mut(node) {
            *slot = colour;
        }
    }
}

/// The node number of a variant.
fn variant_node(id: VariantId, layout_count: usize) -> usize {
    layout_count.saturating_add(id.index() as usize)
}

/// The id of the layout at an index.
fn layout_id(index: usize) -> LayoutId {
    LayoutId::new(u32::try_from(index).unwrap_or(u32::MAX))
}

/// The id of the variant at an index.
fn variant_id(index: usize) -> VariantId {
    VariantId::new(u32::try_from(index).unwrap_or(u32::MAX))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{StructDef, VariantDef};

    /// The layouts of a program on the Apple target, or the test fails.
    fn laid_out(program: &Program) -> Layouts {
        match Layouts::new(program, Target::Arm64Apple) {
            Ok(found) => found,
            Err(error) => panic!("no layout: {error}"),
        }
    }

    #[test]
    fn an_array_is_its_elements_with_the_alignment_of_one() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Row".to_string(),
            fields: vec![
                Lay::Leaf(Ty::I64),
                Lay::array(Lay::Leaf(Ty::Ptr), 3),
                Lay::array(Lay::array(Lay::Leaf(Ty::I64), 2), 0),
                Lay::Leaf(Ty::I64),
            ],
        });
        let found = laid_out(&program);
        let row = found.of_struct(LayoutId::new(0)).expect("the struct");
        assert_eq!(row.offsets, vec![0, 8, 32, 32]);
        assert_eq!(row.size_align(), SizeAlign::new(40, 8));
        let nested = Lay::array(Lay::array(Lay::Struct(LayoutId::new(0)), 3), 2);
        assert_eq!(found.of_lay(&nested), Some(SizeAlign::new(240, 8)));
        assert_eq!(found.of_lay(Lay::array(Lay::Leaf(Ty::I64), u64::MAX)), None);
    }

    #[test]
    fn an_array_too_large_for_a_word_has_no_layout() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Huge".to_string(),
            fields: vec![Lay::array(Lay::Leaf(Ty::I64), u64::MAX / 4)],
        });
        assert_eq!(
            Layouts::new(&program, Target::X8664Linux),
            Err(LayoutError::Overflow)
        );
    }

    #[test]
    fn a_lay_alone_reads_only_what_it_holds() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Huge".to_string(),
            fields: vec![Lay::array(Lay::Leaf(Ty::I64), u64::MAX / 4)],
        });
        program.layouts.push(StructDef {
            name: "Pair".to_string(),
            fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I8)],
        });
        let target = Target::X8664Linux;
        let pair = Lay::array(Lay::Struct(LayoutId::new(1)), 2);
        assert_eq!(
            lay_alone(&program, target, &pair),
            Ok(SizeAlign::new(32, 8))
        );
        let huge = Lay::Struct(LayoutId::new(0));
        assert_eq!(
            lay_alone(&program, target, &huge),
            Err(LayoutError::Overflow)
        );
        // `2^61` words are `2^64` bytes: one past the largest size.
        let words = Lay::array(Lay::Leaf(Ty::I64), 1 << 61);
        assert_eq!(
            lay_alone(&program, target, &words),
            Err(LayoutError::Overflow)
        );
    }

    #[test]
    fn a_struct_that_holds_itself_through_an_array_has_no_layout() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Loop".to_string(),
            fields: vec![Lay::array(Lay::Struct(LayoutId::new(0)), 2)],
        });
        assert!(matches!(
            Layouts::new(&program, Target::Arm64Apple),
            Err(LayoutError::LayoutCycle { .. })
        ));
    }

    #[test]
    fn a_niche_is_one_word_with_no_tag() {
        let mut program = Program::new();
        let ctor = |name: &str, fields: Vec<Ty>| crate::rir::CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        program.variants.push(VariantDef {
            name: "Link".to_string(),
            ctors: vec![ctor("end", vec![]), ctor("next", vec![Ty::Ptr])],
            untagged: false,
            tagged: None,
        });
        program.variants.push(VariantDef {
            name: "Word".to_string(),
            ctors: vec![ctor("some", vec![Ty::I64]), ctor("none", vec![])],
            untagged: false,
            tagged: None,
        });
        let found = laid_out(&program);
        let link = found.of_variant(VariantId::new(0)).expect("the niche");
        assert_eq!(link.size_align(), SizeAlign::new(8, 8));
        assert_eq!((link.tag_offset, link.payload_offset), (0, 0));
        assert_eq!(link.niche, Some(1));
        let word = found.of_variant(VariantId::new(1)).expect("the option");
        assert_eq!(word.size_align(), SizeAlign::new(16, 8));
        assert_eq!(word.niche, None);
    }
}
