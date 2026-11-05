//! The C ABI of `CallSymbol` for each target.
//!
//! LLVM does not classify a struct that crosses to C: `declare void @f({ i64,
//! i64, i64 })` is not what a C compiler calls. This module answers, for a
//! target and a symbol, how each parameter and the result are written, and the
//! emitter follows the answer.
//!
//! What crosses: a leaf (an integer of any width, a `byte` as an `unsigned
//! char`, a float as a `float` or a `double`, an address, a variant with no
//! field as a word, a niche variant as its address), a signed integer,
//! `Integer`, a struct, and a variant with fields,
//! which crosses as the struct of lang.md 5: the tag word, then the payload.
//! An array inside a struct is its elements one after the other, which is
//! what C makes of `T a[n]` in a struct. A struct of size 0 does not cross,
//! because C has no empty struct. A struct of more leaves than
//! [`MOST_LEAVES`] crosses through memory with no leaf listed: the program
//! hands it over from a block and takes it back into one.
//!
//! **A leaf.** An integer of 8 or of 16 bits is extended to a register by
//! the caller, by its sign: `zeroext` on an unsigned one and on a `byte`,
//! `signext` on a signed one, on an argument and on a result alike. One of
//! 32 or of 64 bits carries neither.
//!
//! **The rule, both targets.** A struct of up to 8 bytes is [`Pass::Words`]
//! of one, of up to 16 bytes [`Pass::Words`] of two, larger is
//! [`Pass::Memory`]. A float leaf, `float` or `double`, crosses on its own
//! in a vector register on both targets.
//!
//! **x86-64 System V.** Six integer registers and eight vector ones. Each
//! word of a struct is of one class: SSE where every scalar in it, of every
//! member of a union, is a float, and INTEGER otherwise. A `Memory` result
//! takes the first integer register for its address. Parameters are taken
//! left to right: `Direct` takes one register of its class, `Words(n)` takes
//! one of each word's class when all are free, and when they are not it
//! becomes `Memory` and takes none, or, with no integer register left and
//! one word, lands on the stack as an integer of its size. Later arguments
//! still take what is free. Each word of a struct in registers has a type of
//! its own. An SSE word is `double`, `<2 x float>` where two floats sit in
//! it, or `float` where one sits alone. An INTEGER word is the scalar that
//! starts it, when it is a word, an address, or a narrower integer with
//! nothing after it in the word; and otherwise an integer of as many bytes
//! as the struct has left, eight at most, so three bytes cross as an `i24`.
//! In a variant the scalar that starts the payload is the one of the
//! constructor C keeps the union as: the one of the largest alignment, and
//! of the largest size among those. A struct that holds a scalar where the
//! alignment of that scalar does not divide, as a field at alignment 1 may
//! sit, goes through memory whatever its size.
//!
//! **arm64 macOS.** No counting: a small struct stays whole. A homogeneous
//! aggregate, one to four floats of one type and nothing else, crosses in
//! that many vector registers, an argument as `[n x float]` or
//! `[n x double]` and a result as the literal struct of them, whatever its
//! size. Any other struct as an argument is whole words, whatever its size,
//! and as a result of up to 8 bytes an integer of exactly its size.
//!
//! `clang` is the specification here, as it is for [`crate::layout`], and
//! `tests/abi.rs` compares every answer of this module with the `declare` line
//! `clang -S -emit-llvm` writes for the same C prototype, on both triples.

use crate::layout::{Layouts, Target};
use crate::rir::{CType, Lay, LayoutId, LeavesError, MOST_LEAVES, Program, Symbol, Ty, VariantId};

/// How many integer registers the C ABI of x86-64 hands arguments in.
const INTEGER_REGISTERS: u8 = 6;

/// How many vector registers the C ABI of x86-64 hands arguments in.
const VECTOR_REGISTERS: u8 = 8;

/// The most floats a homogeneous aggregate of arm64 holds.
const MOST_MEMBERS: u64 = 4;

/// How one parameter or one result of a C function crosses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    /// A leaf or an `Integer`: one LLVM argument of the type it has.
    Direct,
    /// A struct as that many words in registers: 1 or 2, or on arm64 the
    /// count of floats of a homogeneous aggregate, 1 to 4.
    Words(u8),
    /// A struct through memory.
    Memory {
        /// How many bytes it takes.
        size: u64,
    },
}

/// How a whole C function is written: what each parameter does and what the
/// result does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SymbolAbi {
    /// One entry for each parameter, in order.
    pub params: Vec<Pass>,
    /// What the result does, or `None` when the function gives nothing back.
    pub result: Option<Pass>,
}

/// Why something cannot cross to C.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AbiError {
    /// A struct of size 0. C has no empty struct, so there is nothing to pass.
    EmptyStruct(String),
    /// Something the program does not have, or that holds itself, or that is
    /// past the bounds of this module. The verifier refuses each of these; this
    /// says which one instead of panicking.
    Broken(String),
}

impl std::fmt::Display for AbiError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AbiError::EmptyStruct(name) => write!(
                out,
                "the struct `{name}` has no field, and C has no empty struct"
            ),
            AbiError::Broken(what) => write!(out, "{what}"),
        }
    }
}

/// The LLVM type of one machine word that crosses, or of one float of a
/// homogeneous aggregate.
///
/// An address stays an address wherever the C ABI lets it: word by word on
/// x86-64, and on arm64 for a struct whose every scalar is an address. It does
/// not everywhere. A mixed struct on arm64 is `[2 x i64]`, a struct result on
/// arm64 is a word array whatever it holds, and a one-word struct that finds
/// no register on x86-64 is one plain `i64`. In each of those an address
/// crosses as a word, which `clang` writes as a `ptrtoint` of the value; the
/// emitter has the value in a block of memory already, so it stores an address
/// and loads a word and writes no `ptrtoint` of its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// `i64`.
    Int,
    /// `ptr`.
    Pointer,
    /// An integer of that many bytes, fewer than eight: `i8`, `i16`, `i24`
    /// and so on. It is what a struct that ends inside the word crosses as.
    Short(u8),
    /// `float`: one float, alone in a word of the SSE class or a member of a
    /// homogeneous aggregate.
    Float,
    /// `double`.
    Double,
    /// `<2 x float>`: two floats in one word of the SSE class.
    Floats,
}

impl Word {
    /// What LLVM calls it.
    pub fn text(self) -> String {
        match self {
            Word::Int => "i64".to_string(),
            Word::Pointer => "ptr".to_string(),
            Word::Short(bytes) => format!("i{}", u32::from(bytes) * 8),
            Word::Float => "float".to_string(),
            Word::Double => "double".to_string(),
            Word::Floats => "<2 x float>".to_string(),
        }
    }

    /// True when it goes in a vector register: a word of the SSE class.
    pub fn is_vector(self) -> bool {
        matches!(self, Word::Float | Word::Double | Word::Floats)
    }

    /// How many bytes it takes.
    fn size(self) -> u64 {
        match self {
            Word::Float => 4,
            Word::Short(bytes) => u64::from(bytes),
            Word::Int | Word::Pointer | Word::Double | Word::Floats => 8,
        }
    }

    /// The integer of that many bytes: a word for eight, and for more.
    fn of_bytes(bytes: u64) -> Word {
        match u8::try_from(bytes) {
            Ok(short) if short < 8 => Word::Short(short),
            _ => Word::Int,
        }
    }
}

/// One leaf of what crosses, and the byte it sits at inside the block of
/// memory the value crosses in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeafPlace {
    /// How many bytes past the start of the block.
    pub offset: u64,
    /// What the leaf is. A variant is one leaf, however many scalars it takes.
    pub ty: Ty,
}

/// Everything one C type needs to cross: how it is passed before the registers
/// are counted, how large it is, what each of its words holds, and where each
/// of its leaves sits.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Crossing {
    /// How it is passed, before the register counting of x86-64.
    pub pass: Pass,
    /// Its size in bytes.
    pub size: u64,
    /// Its alignment in bytes.
    pub align: u64,
    /// The LLVM type of each word, when it crosses in words.
    pub words: Vec<Word>,
    /// True when every scalar it holds is an address. `clang` writes a pointer
    /// and not a word for such a struct on arm64.
    pub all_pointers: bool,
    /// True when it is a homogeneous aggregate of arm64: its words are its
    /// floats, one after the other, and not machine words.
    pub homogeneous: bool,
    /// True when it is a float leaf, which crosses in a vector register.
    pub vector: bool,
    /// True when this parameter is a `Words(1)` that found no register free,
    /// so its one word lands on the stack. `clang` coerces such a struct to
    /// an integer of its size whatever its word holds, and does not go
    /// through `byval`. Only the register counting of x86-64 sets it.
    pub on_stack: bool,
    /// True when a scalar of it sits at an offset its own alignment does
    /// not divide, as a field at alignment 1 may. On x86-64 such a struct
    /// crosses through memory whatever its size.
    pub misaligned: bool,
    /// Where each of its leaves sits, when it crosses through a block of
    /// memory. A leaf that crosses on its own has none, and neither has a
    /// struct of more leaves than [`MOST_LEAVES`], which only crosses from a
    /// block of the program and into one.
    pub leaves: Vec<LeafPlace>,
}

/// Everything one C function needs to cross: how each of its parts is passed
/// and what each of those parts holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Crossings {
    /// How each parameter and the result are passed.
    pub abi: SymbolAbi,
    /// What each parameter holds, in order.
    pub params: Vec<Crossing>,
    /// What the result holds, when there is one.
    pub result: Option<Crossing>,
}

/// How each parameter and the result of one C function cross, on one target.
///
/// This is what the emitter follows. A type that cannot cross is an
/// [`AbiError`] and never a panic.
pub fn classify(
    program: &Program,
    layouts: &Layouts,
    target: Target,
    symbol: &Symbol,
) -> Result<SymbolAbi, AbiError> {
    Ok(crossings(program, layouts, target, symbol)?.abi)
}

/// [`classify`], with what each parameter and the result hold kept as well:
/// the emitter needs the words and the leaves to write the call.
pub fn crossings(
    program: &Program,
    layouts: &Layouts,
    target: Target,
    symbol: &Symbol,
) -> Result<Crossings, AbiError> {
    // What x86-64 makes of a small struct with a scalar off its alignment.
    let through_memory = |mut found: Crossing| {
        let small = matches!(found.pass, Pass::Words(_));
        if target == Target::X8664Linux && found.misaligned && small && !found.homogeneous {
            found.pass = Pass::Memory { size: found.size };
        }
        found
    };
    let result = match symbol.result {
        None => None,
        Some(ctype) => Some(through_memory(crossing(program, layouts, ctype)?)),
    };
    let mut params = Vec::with_capacity(symbol.params.len());
    for ctype in &symbol.params {
        params.push(through_memory(crossing(program, layouts, *ctype)?));
    }
    let mut passes: Vec<Pass> = params.iter().map(|found| found.pass).collect();
    if target == Target::X8664Linux {
        count_registers(
            &mut passes,
            &mut params,
            result.as_ref().map(|found| found.pass),
        );
    }
    Ok(Crossings {
        abi: SymbolAbi {
            params: passes,
            result: result.as_ref().map(|found| found.pass),
        },
        params,
        result,
    })
}

/// The register counting of x86-64 System V, of the integer registers and
/// of the vector ones apart.
///
/// A struct is never split between registers and the stack, so a struct
/// that does not find a register for each of its words goes through memory
/// whole and takes no register at all. One exception: where no integer
/// register is left and the struct is one word, `clang` lets it land on the
/// stack as a plain integer of its size and does not go through `byval`, so
/// the pass does not change and only the type of its word does
/// ([`Crossing::on_stack`]). The arguments after either still take what is
/// free.
fn count_registers(passes: &mut [Pass], params: &mut [Crossing], result: Option<Pass>) {
    let mut integers = INTEGER_REGISTERS;
    let mut vectors = VECTOR_REGISTERS;
    if matches!(result, Some(Pass::Memory { .. })) {
        // The address the result is written to is the first argument.
        integers = integers.saturating_sub(1);
    }
    for (pass, found) in passes.iter_mut().zip(params) {
        match *pass {
            Pass::Direct if found.vector => vectors = vectors.saturating_sub(1),
            Pass::Direct => integers = integers.saturating_sub(1),
            Pass::Words(_) => {
                let wanted = found.words.iter().filter(|word| word.is_vector()).count();
                let wanted = u8::try_from(wanted).unwrap_or(u8::MAX);
                let others = u8::try_from(found.words.len())
                    .unwrap_or(u8::MAX)
                    .saturating_sub(wanted);
                if integers >= others && vectors >= wanted {
                    integers -= others;
                    vectors -= wanted;
                } else if integers == 0 && found.size <= 8 {
                    found.on_stack = true;
                } else {
                    *pass = Pass::Memory { size: found.size };
                }
            }
            // A struct through memory is on the stack and takes no register.
            Pass::Memory { .. } => {}
        }
    }
}

/// What one C type needs to cross, worked out once.
pub fn crossing(program: &Program, layouts: &Layouts, ctype: CType) -> Result<Crossing, AbiError> {
    match ctype {
        // C's `int` is four bytes and crosses in one register.
        CType::Int => Ok(direct(4)),
        CType::ConstPtr => Ok(direct(8)),
        CType::Leaf(Ty::Variant(id)) => {
            let def = program
                .variant(id)
                .ok_or_else(|| AbiError::Broken(format!("no variant has the id {}", id.index())))?;
            let size = variant_size(layouts, id, &def.name)?;
            // A niche is its address, and C sees a pointer that may be null.
            if def.niche().is_some() || def.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
                // A variant with no field is the word its tag is.
                return Ok(direct(size));
            }
            let leaves = vec![LeafPlace {
                offset: 0,
                ty: Ty::Variant(id),
            }];
            let align = layouts.of_variant(id).map_or(8, |found| found.align);
            aggregate(program, layouts, ctype, &def.name, (size, align), leaves)
        }
        // Every other leaf is one scalar, of the size the target gives it.
        // A float goes in a vector register.
        CType::Leaf(ty) | CType::Signed(ty) => match layouts.of_ty(ty) {
            Some(found) => Ok(Crossing {
                vector: ty.is_float(),
                ..direct(found.size)
            }),
            None => Err(AbiError::Broken(format!(
                "the type {ty:?} has no size on the target"
            ))),
        },
        CType::Struct(id) => {
            let def = program
                .layout(id)
                .ok_or_else(|| AbiError::Broken(format!("no layout has the id {}", id.index())))?;
            let whole = layouts.of_layout(id).ok_or_else(|| {
                AbiError::Broken(format!("the struct `{}` has no layout", def.name))
            })?;
            let size = whole.size;
            // A struct of size 0 is refused from its size, before anything
            // walks over it: it holds no scalar however deep it is, and a tree
            // of empty structs has more nodes than leaves.
            if size == 0 {
                return Err(AbiError::EmptyStruct(def.name.clone()));
            }
            // A struct of more leaves than a struct lists is more than two
            // words, so it crosses through memory; it is handed over from a
            // block and comes back into one, and no leaf of it is listed.
            let leaves = match program.layout_leaves(id) {
                Err(LeavesError::TooMany(_) | LeavesError::TooManyInArray) => Vec::new(),
                Err(LeavesError::Cycle(_) | LeavesError::Unknown(_)) | Ok(_) => {
                    leaf_places(program, layouts, id)?
                }
            };
            aggregate(
                program,
                layouts,
                ctype,
                &def.name,
                (size, whole.align),
                leaves,
            )
        }
    }
}

/// A leaf or an `Integer`, which crosses in one LLVM argument of its own type.
fn direct(size: u64) -> Crossing {
    Crossing {
        pass: Pass::Direct,
        size,
        align: size,
        words: Vec::new(),
        all_pointers: false,
        homogeneous: false,
        vector: false,
        on_stack: false,
        misaligned: false,
        leaves: Vec::new(),
    }
}

/// A struct, or a variant with fields, which crosses through a block of
/// memory: in registers when it is one or two words, and on the stack when it
/// is larger.
fn aggregate(
    program: &Program,
    layouts: &Layouts,
    ctype: CType,
    name: &str,
    (size, align): (u64, u64),
    leaves: Vec<LeafPlace>,
) -> Result<Crossing, AbiError> {
    if size == 0 {
        return Err(AbiError::EmptyStruct(name.to_string()));
    }
    let count = words_in(size);
    // A homogeneous aggregate of arm64 is four doubles at most, so the
    // floats are only looked for in a type of four words or less.
    let arm64 = layouts.target() == Target::Arm64Apple;
    let looked = if arm64 { MOST_MEMBERS } else { 2 };
    if count > looked {
        return Ok(through(size, align, leaves));
    }
    // The words are only read when the struct crosses in registers, so the
    // walk over the scalars runs for those alone.
    let parts = scalar_parts(program, layouts, ctype)?;
    if arm64 && let Some(member) = homogeneous(&parts, size) {
        let members = u8::try_from(size / member.size()).unwrap_or(1);
        return Ok(Crossing {
            pass: Pass::Words(members),
            size,
            align,
            words: vec![member; usize::from(members)],
            all_pointers: false,
            homogeneous: true,
            vector: false,
            on_stack: false,
            misaligned: false,
            leaves,
        });
    }
    if count > 2 {
        return Ok(through(size, align, leaves));
    }
    let mut words = Vec::with_capacity(count as usize);
    for index in 0..count {
        words.push(word_at(&parts, index.saturating_mul(8), size));
    }
    let all_pointers = !parts.is_empty() && parts.iter().all(|part| part.pointer);
    // Every scalar is as aligned as it is large.
    let misaligned = parts
        .iter()
        .any(|part| part.size > 1 && !part.offset.is_multiple_of(part.size));
    let passed = u8::try_from(count).unwrap_or(2);
    Ok(Crossing {
        pass: Pass::Words(passed),
        size,
        align,
        words,
        all_pointers,
        homogeneous: false,
        vector: false,
        // Only the register counting knows, and it runs over a whole symbol.
        on_stack: false,
        misaligned,
        leaves,
    })
}

/// A struct too large for registers, which crosses through memory.
fn through(size: u64, align: u64, leaves: Vec<LeafPlace>) -> Crossing {
    Crossing {
        pass: Pass::Memory { size },
        size,
        align,
        words: Vec::new(),
        all_pointers: false,
        homogeneous: false,
        vector: false,
        on_stack: false,
        misaligned: false,
        leaves,
    }
}

/// The float a homogeneous aggregate of arm64 is made of, when the scalars
/// are one: every scalar, of every member of a union, a float of one type,
/// and the size that many of them, one to four. A tag is no float, so a
/// variant with a tag is never one.
fn homogeneous(parts: &[Piece], size: u64) -> Option<Word> {
    let first = parts.first()?.float?;
    if !parts.iter().all(|part| part.float == Some(first)) {
        return None;
    }
    let member = match first {
        Ty::F32 => Word::Float,
        _ => Word::Double,
    };
    let members = size / member.size();
    let whole = size.is_multiple_of(member.size());
    (whole && (1..=MOST_MEMBERS).contains(&members)).then_some(member)
}

/// The LLVM type of the word of a struct that starts at the byte `at`, as
/// `clang` writes it for x86-64.
///
/// A word where every scalar, of any member of a union, is a float is of the
/// SSE class: `double`, or of a float that starts it `<2 x float>` where a
/// second float follows it and `float` where none does. Any other word is of
/// the INTEGER class: the scalar that starts there, when it is a word or an
/// address, or a narrower integer with nothing after it in the word; and
/// otherwise an integer of as many bytes as the struct has left, eight at
/// most.
fn word_at(parts: &[Piece], at: u64, size: u64) -> Word {
    let end = at.saturating_add(8);
    let inside: Vec<&Piece> = parts
        .iter()
        .filter(|part| part.offset < end && part.offset.saturating_add(part.size) > at)
        .collect();
    let starts = parts.iter().find(|part| part.kept && part.offset == at);
    if !inside.is_empty() && inside.iter().all(|part| part.float.is_some()) {
        let follows = |offset: u64| {
            parts
                .iter()
                .any(|part| part.kept && part.offset == offset && part.float == Some(Ty::F32))
        };
        return match starts.and_then(|part| part.float) {
            Some(Ty::F32) if follows(at.saturating_add(4)) => Word::Floats,
            Some(Ty::F32) => Word::Float,
            _ => Word::Double,
        };
    }
    match starts {
        Some(part) if part.pointer => Word::Pointer,
        Some(part) if part.size >= 8 => Word::Int,
        Some(part) => {
            let own = part.offset.saturating_add(part.size);
            // What any constructor keeps after it in the word is data too.
            let more = parts
                .iter()
                .any(|other| other.offset < end && other.offset.saturating_add(other.size) > own);
            match more {
                true => Word::of_bytes(size.saturating_sub(at)),
                false => Word::of_bytes(part.size),
            }
        }
        None => Word::of_bytes(size.saturating_sub(at)),
    }
}

/// How many whole words a block of that many bytes takes, the last one
/// counted when the block ends inside it.
pub fn words_in(size: u64) -> u64 {
    size.div_ceil(8)
}

/// The LLVM type of the block of memory a struct crosses in.
pub fn block_type(size: u64) -> String {
    format!("[{} x i64]", words_in(size))
}

/// The size of a variant in memory.
fn variant_size(layouts: &Layouts, id: VariantId, name: &str) -> Result<u64, AbiError> {
    layouts
        .of_variant(id)
        .map(|found| found.size)
        .ok_or_else(|| AbiError::Broken(format!("the variant `{name}` has no layout")))
}

/// One thing the walk over the leaves of a struct still has to take apart.
enum Part {
    /// One leaf at a byte offset.
    Leaf(Ty, u64),
    /// One struct at a byte offset.
    Struct(LayoutId, u64),
    /// One array at a byte offset.
    Array(Lay, u64, u64),
}

/// The elements of an array at a byte offset, each with the byte it sits at,
/// in order. Every element here holds a leaf, so an array of more elements
/// than a struct may have leaves is refused before anything is made of it.
fn array_elements(
    layouts: &Layouts,
    of: &Lay,
    count: u64,
    base: u64,
) -> Result<Vec<(Lay, u64)>, AbiError> {
    if count > MOST_LEAVES {
        return Err(too_many());
    }
    let size = layouts
        .of_lay(of)
        .ok_or_else(|| AbiError::Broken("an array holds what has no layout".to_string()))?
        .size;
    let mut found = Vec::with_capacity(count as usize);
    for index in 0..count {
        let at = index
            .checked_mul(size)
            .and_then(|inside| base.checked_add(inside))
            .ok_or_else(past)?;
        found.push((of.clone(), at));
    }
    Ok(found)
}

/// Where every leaf of a struct sits, in the order the struct declares them,
/// which is the order of `Program::layout_leaves`. A leaf that is a variant is
/// one leaf here, because it is one value of the RIR.
///
/// The bound is the one the verifier reads, [`MOST_LEAVES`], so a struct the
/// verifier lets cross is never refused here for its size. The walk ends in
/// time all the same: a part of size 0 is left out, so every part it visits
/// holds a leaf, and it stops at the first leaf past the bound, which leaves
/// it the ancestors of that many leaves to visit.
fn leaf_places(
    program: &Program,
    layouts: &Layouts,
    id: LayoutId,
) -> Result<Vec<LeafPlace>, AbiError> {
    let mut found = Vec::new();
    let mut stack = vec![Part::Struct(id, 0)];
    while let Some(part) = stack.pop() {
        match part {
            Part::Leaf(ty, offset) => {
                if found.len() as u64 >= MOST_LEAVES {
                    return Err(too_many());
                }
                found.push(LeafPlace { offset, ty });
            }
            Part::Struct(id, offset) => {
                let mut kids = Vec::new();
                for (field, at) in struct_fields(program, layouts, id, offset)? {
                    kids.push(part_of(field, at));
                }
                // The stack takes the last field first, so the fields come out
                // in the order they are declared.
                stack.extend(kids.into_iter().rev());
            }
            Part::Array(of, count, offset) => {
                let kids = array_elements(layouts, &of, count, offset)?;
                stack.extend(kids.into_iter().rev().map(|(lay, at)| part_of(lay, at)));
            }
        }
    }
    Ok(found)
}

/// A field of a struct, as a part of the walk over the leaves.
fn part_of(field: Lay, at: u64) -> Part {
    match field {
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => Part::Leaf(ty, at),
        Lay::Struct(id) => Part::Struct(id, at),
        Lay::Array { of, count } => Part::Array(*of, count, at),
        // The same bytes, wherever they sit.
        Lay::Unaligned(of) => part_of(*of, at),
    }
}

/// A field of a struct, as a part of the walk over the scalars.
fn scalar_of(field: Lay, at: u64, kept: bool) -> Scalar {
    match field {
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => Scalar::Leaf(ty, at, kept),
        Lay::Struct(id) => Scalar::Struct(id, at, kept),
        Lay::Array { of, count } => Scalar::Array(*of, count, at, kept),
        Lay::Unaligned(of) => scalar_of(*of, at, kept),
    }
}

/// The fields of one struct with the byte each of them sits at, the ones that
/// hold nothing left out.
///
/// A field of size 0 is a struct of empty structs, however deep it goes, and
/// it holds no scalar and no leaf. Leaving it out here is what `layout_leaves`
/// comes out with anyway, and it is what keeps both walks below linear in what
/// they find: without it, a struct of two of a struct of two of an empty
/// struct, thirty deep, is a billion nodes and not one leaf.
fn struct_fields(
    program: &Program,
    layouts: &Layouts,
    id: LayoutId,
    base: u64,
) -> Result<Vec<(Lay, u64)>, AbiError> {
    let def = program
        .layout(id)
        .ok_or_else(|| AbiError::Broken(format!("no layout has the id {}", id.index())))?;
    let layout = layouts
        .of_struct(id)
        .ok_or_else(|| AbiError::Broken(format!("the struct `{}` has no layout", def.name)))?;
    let mut found = Vec::with_capacity(def.fields.len());
    for (index, field) in def.fields.iter().enumerate() {
        let number = u32::try_from(index).unwrap_or(u32::MAX);
        let inside = layout.offset(number).ok_or_else(|| {
            AbiError::Broken(format!(
                "the field {number} of the struct `{}` has no offset",
                def.name
            ))
        })?;
        let at = base.checked_add(inside).ok_or_else(past)?;
        let holds = layouts
            .of_lay(field)
            .ok_or_else(|| {
                AbiError::Broken(format!(
                    "the field {number} of the struct `{}` has no layout",
                    def.name
                ))
            })?
            .size;
        if holds == 0 {
            continue;
        }
        found.push((field.clone(), at));
    }
    Ok(found)
}

/// One scalar of what crosses, as C lays it out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Piece {
    /// The byte it sits at.
    offset: u64,
    /// How many bytes it takes.
    size: u64,
    /// It is an address.
    pointer: bool,
    /// The float type it is, when it is a float.
    float: Option<Ty>,
    /// It is of the member C keeps a union as, or of no union at all: the
    /// type of a word is read off these. A scalar of another member of a
    /// union is data all the same.
    kept: bool,
}

/// One thing the walk over the scalars still has to take apart, with
/// whether it is of the member C keeps a union as.
enum Scalar {
    /// Bytes that belong to no leaf: the tag of a variant of the tag shape,
    /// at an offset, of a size.
    Tag(u64, u64, bool),
    /// One leaf at a byte offset.
    Leaf(Ty, u64, bool),
    /// One struct at a byte offset.
    Struct(LayoutId, u64, bool),
    /// One array at a byte offset.
    Array(Lay, u64, u64, bool),
}

/// Every scalar one C type holds, with the bytes it takes, in the order C
/// declares them.
///
/// A variant is its tag and then the fields of each constructor, which is the
/// struct with a union that C sees. C keeps a union as one of its members,
/// the one of the largest alignment and of the largest size among those, the
/// first of them when two are alike, and the scalars of that constructor are
/// the ones the type of a word is read off.
///
/// It runs for a type of four words or less alone, and that bounds the
/// walk: a part of size 0 is left out, so a struct of thirty-two bytes holds
/// thirty-two scalars at most outside a variant, and the tag is a word, so
/// such a type holds at most three variants with a field and a tag, whose
/// constructors hold no more bytes than the type each. A constructor of a
/// variant with no tag holds no more bytes than the type.
fn scalar_parts(
    program: &Program,
    layouts: &Layouts,
    ctype: CType,
) -> Result<Vec<Piece>, AbiError> {
    let mut found: Vec<Piece> = Vec::new();
    let mut stack = match ctype {
        CType::Int => return Ok(Vec::new()),
        CType::ConstPtr => vec![Scalar::Leaf(Ty::Ptr, 0, true)],
        CType::Leaf(ty) | CType::Signed(ty) => vec![Scalar::Leaf(ty, 0, true)],
        CType::Struct(id) => vec![Scalar::Struct(id, 0, true)],
    };
    while let Some(part) = stack.pop() {
        match part {
            Scalar::Tag(offset, size, kept) => found.push(Piece {
                offset,
                size,
                pointer: false,
                float: None,
                kept,
            }),
            Scalar::Leaf(Ty::Variant(id), offset, kept) => {
                let kids = variant_parts(program, layouts, id, offset, kept)?;
                stack.extend(kids.into_iter().rev());
            }
            // A code address never reaches here: `no_code_across_c` refuses a
            // symbol that holds one. It is an address all the same.
            Scalar::Leaf(ty, offset, kept) => {
                let size = layouts
                    .of_ty(ty)
                    .ok_or_else(|| {
                        AbiError::Broken(format!("the type {ty:?} has no size on the target"))
                    })?
                    .size;
                found.push(Piece {
                    offset,
                    size,
                    pointer: matches!(ty, Ty::Ptr | Ty::Code),
                    float: ty.is_float().then_some(ty),
                    kept,
                });
            }
            Scalar::Struct(id, offset, kept) => {
                let mut kids = Vec::new();
                for (field, at) in struct_fields(program, layouts, id, offset)? {
                    kids.push(scalar_of(field, at, kept));
                }
                stack.extend(kids.into_iter().rev());
            }
            Scalar::Array(of, count, offset, kept) => {
                let kids = array_elements(layouts, &of, count, offset)?;
                stack.extend(
                    kids.into_iter()
                        .rev()
                        .map(|(lay, at)| scalar_of(lay, at, kept)),
                );
            }
        }
    }
    Ok(found)
}

/// The tag of a variant and then the fields of each of its constructors, each
/// with the byte it sits at and whether it is of the constructor C keeps the
/// union as. A variant with no tag is the fields alone.
fn variant_parts(
    program: &Program,
    layouts: &Layouts,
    id: VariantId,
    base: u64,
    kept: bool,
) -> Result<Vec<Scalar>, AbiError> {
    let def = program
        .variant(id)
        .ok_or_else(|| AbiError::Broken(format!("no variant has the id {}", id.index())))?;
    let layout = layouts
        .of_variant(id)
        .ok_or_else(|| AbiError::Broken(format!("the variant `{}` has no layout", def.name)))?;
    // A niche has no tag: it is the one address.
    if layout.niche.is_some() {
        return Ok(vec![Scalar::Leaf(Ty::Ptr, base, kept)]);
    }
    // One with no tag is its union alone, and one of the niche shape the
    // fields of the constructor held, its one member with bytes (`lang.md`
    // 5).
    let mut found = Vec::new();
    if !layout.untagged && layout.held.is_none() {
        found.push(Scalar::Tag(
            base.checked_add(layout.tag_offset).ok_or_else(past)?,
            layout.tag_size,
            kept,
        ));
    }
    // The member a C union is kept as: the largest alignment, then the
    // largest size, and the first of those that are alike. A constructor
    // that holds nothing is no member of the union.
    let mut union_is: Option<(usize, u64, u64)> = None;
    for (number, ctor) in def.ctors.iter().enumerate() {
        let which = u32::try_from(number).unwrap_or(u32::MAX);
        let Some(payload) = layout.ctor(which) else {
            continue;
        };
        let larger = union_is.is_none_or(|(_, align, size)| {
            payload.align > align || (payload.align == align && payload.size > size)
        });
        if !ctor.fields.is_empty() && larger {
            union_is = Some((number, payload.align, payload.size));
        }
    }
    for (number, ctor) in def.ctors.iter().enumerate() {
        let which = u32::try_from(number).unwrap_or(u32::MAX);
        let payload = layout.ctor(which).ok_or_else(|| {
            AbiError::Broken(format!(
                "the constructor {which} of `{}` has no layout",
                def.name
            ))
        })?;
        let of_union = union_is.is_some_and(|(found, _, _)| found == number);
        for (index, ty) in ctor.fields.iter().enumerate() {
            let field = u32::try_from(index).unwrap_or(u32::MAX);
            let inside = payload.offset(field).ok_or_else(|| {
                AbiError::Broken(format!(
                    "the field {field} of the constructor {which} of `{}` has no offset",
                    def.name
                ))
            })?;
            let at = base
                .checked_add(layout.payload_offset)
                .and_then(|found| found.checked_add(inside))
                .ok_or_else(past)?;
            found.push(Scalar::Leaf(*ty, at, kept && of_union));
        }
    }
    Ok(found)
}

/// The error for an offset past the machine word.
fn past() -> AbiError {
    AbiError::Broken("an offset in a C type does not fit in a machine word".to_string())
}

/// The error for a struct of more leaves than one that crosses to C may have.
fn too_many() -> AbiError {
    AbiError::Broken(format!("a C type holds more than {MOST_LEAVES} leaves"))
}

/// The LLVM type of each word a struct crosses in as an ARGUMENT, in order.
///
/// On x86-64 each word keeps what sits at its offset, unless the struct found
/// no register: `clang` coerces the one eightbyte that lands on the stack to
/// an integer of the size of the struct, an address too
/// ([`Crossing::on_stack`]). On arm64 `clang` writes one type for the whole
/// struct: a pointer when every scalar of it is an address, and a word
/// otherwise, whatever the size of the struct.
pub fn parameter_words(target: Target, found: &Crossing) -> Vec<Word> {
    match target {
        Target::Arm64Apple if found.homogeneous => found.words.clone(),
        Target::Arm64Apple => {
            let kind = if found.all_pointers {
                Word::Pointer
            } else {
                Word::Int
            };
            vec![kind; found.words.len()]
        }
        Target::X8664Linux if found.on_stack => vec![Word::of_bytes(found.size)],
        Target::X8664Linux => found.words.clone(),
    }
}

/// The LLVM type of each word a struct comes back in as a RESULT, in order.
///
/// On arm64 a result is a word array whatever the words hold, which is not
/// what a parameter of the same struct is, and a result of fewer than eight
/// bytes is an integer of exactly that many; this is what `clang` writes.
pub fn result_words(target: Target, found: &Crossing) -> Vec<Word> {
    match target {
        Target::Arm64Apple if found.homogeneous => found.words.clone(),
        Target::Arm64Apple if found.words.len() == 1 => vec![Word::of_bytes(found.size)],
        Target::Arm64Apple => vec![Word::Int; found.words.len()],
        Target::X8664Linux => found.words.clone(),
    }
}

/// The byte the word `index` of a struct sits at in its block: a machine
/// word each, or one float after the other in a homogeneous aggregate.
pub fn word_offset(found: &Crossing, index: usize) -> u64 {
    let stride = match (found.homogeneous, found.words.first()) {
        (true, Some(member)) => member.size(),
        _ => 8,
    };
    u64::try_from(index).unwrap_or(0).saturating_mul(stride)
}

/// The LLVM type the words of a struct are handed over as where they stay one
/// value: the word itself for one, an array for two.
pub fn words_type(words: &[Word]) -> String {
    match words {
        [only] => only.text(),
        many => format!(
            "[{} x {}]",
            many.len(),
            many.first().map_or(Word::Int, |word| *word).text()
        ),
    }
}

/// The LLVM type a struct argument is handed over as where its words stay
/// one value: [`words_type`], and of a homogeneous aggregate always the
/// array of its floats, one float too, as `clang` writes it.
pub fn whole_type(found: &Crossing, words: &[Word]) -> String {
    match (found.homogeneous, words.first()) {
        (true, Some(member)) => format!("[{} x {}]", words.len(), member.text()),
        _ => words_type(words),
    }
}

/// The LLVM type the words of a struct come back as on x86-64, where a result
/// of two words is a literal struct.
fn literal(words: &[Word]) -> String {
    match words {
        [only] => only.text(),
        many => {
            let mut out = String::from("{ ");
            for (index, word) in many.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(&word.text());
            }
            out.push_str(" }");
            out
        }
    }
}

/// True when the words of a struct argument are handed over as one LLVM value
/// and not as one argument each. Only arm64 does that.
pub fn words_stay_whole(target: Target) -> bool {
    target == Target::Arm64Apple
}

/// The LLVM parameters a struct that crosses is written as, with the
/// attributes that stand with each, in the order of the argument list.
///
/// A `Pass::Direct` has none of these: a leaf keeps the type
/// [`crate::llvm::ty::ctype_text`] gives it.
pub fn struct_parameters(target: Target, pass: Pass, found: &Crossing) -> Vec<String> {
    match pass {
        Pass::Direct => Vec::new(),
        Pass::Words(_) => {
            let words = parameter_words(target, found);
            if words_stay_whole(target) {
                vec![format!("{} noundef", whole_type(found, &words))]
            } else {
                words
                    .iter()
                    .map(|word| format!("{} noundef", word.text()))
                    .collect()
            }
        }
        Pass::Memory { size } => match target {
            // The caller makes the copy and passes its address.
            Target::Arm64Apple => vec!["ptr noundef".to_string()],
            Target::X8664Linux => {
                vec![format!("ptr noundef byval({}) align 8", block_type(size))]
            }
        },
    }
}

/// The LLVM type a struct result comes back as, or `None` when it comes back
/// through memory and the function is `void`.
pub fn struct_result(target: Target, pass: Pass, found: &Crossing) -> Option<String> {
    match pass {
        Pass::Direct | Pass::Memory { .. } => None,
        // A homogeneous aggregate comes back as the struct of its floats,
        // which is what `clang` writes.
        Pass::Words(_) if found.homogeneous => Some(literal(&found.words)),
        Pass::Words(_) => {
            let words = result_words(target, found);
            Some(if words_stay_whole(target) {
                words_type(&words)
            } else {
                literal(&words)
            })
        }
    }
}

/// The first parameter of a C function whose result comes back through memory:
/// the address the result is written to, which has the alignment of the
/// struct.
pub fn sret_parameter(size: u64, align: u64) -> String {
    format!("ptr sret({}) align {}", block_type(size), align.max(1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{CtorDef, StructDef, VariantDef};

    /// A program with the structs and variants the tests below cross with.
    fn program() -> Program {
        let mut program = Program::new();
        program.variants = vec![
            VariantDef {
                name: "Decision".to_string(),
                ctors: vec![bare("yes"), bare("no")],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "OptionI64".to_string(),
                ctors: vec![
                    CtorDef {
                        name: "some".to_string(),
                        fields: vec![Ty::I64],
                        memory: None,
                    },
                    bare("none"),
                ],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Either".to_string(),
                ctors: vec![
                    CtorDef {
                        name: "word".to_string(),
                        fields: vec![Ty::I64],
                        memory: None,
                    },
                    CtorDef {
                        name: "address".to_string(),
                        fields: vec![Ty::Ptr],
                        memory: None,
                    },
                ],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Swapped".to_string(),
                ctors: vec![
                    CtorDef {
                        name: "address".to_string(),
                        fields: vec![Ty::Ptr],
                        memory: None,
                    },
                    CtorDef {
                        name: "word".to_string(),
                        fields: vec![Ty::I64],
                        memory: None,
                    },
                ],
                untagged: false,
                tagged: None,
            },
        ];
        program.layouts = vec![
            StructDef {
                name: "One".to_string(),
                fields: vec![Lay::Leaf(Ty::I64)],
            },
            StructDef {
                name: "Two".to_string(),
                fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)],
            },
            StructDef {
                name: "Three".to_string(),
                fields: vec![Lay::Leaf(Ty::I64); 3],
            },
            StructDef {
                name: "Unit".to_string(),
                fields: Vec::new(),
            },
            StructDef {
                name: "Nested".to_string(),
                fields: vec![Lay::Struct(LayoutId::new(1))],
            },
            StructDef {
                name: "Both".to_string(),
                fields: vec![Lay::Leaf(Ty::Ptr), Lay::Leaf(Ty::Ptr)],
            },
            StructDef {
                name: "Address".to_string(),
                fields: vec![Lay::Leaf(Ty::Ptr)],
            },
        ];
        program
    }

    /// A constructor that holds nothing.
    fn bare(name: &str) -> CtorDef {
        CtorDef {
            name: name.to_string(),
            fields: Vec::new(),
            memory: None,
        }
    }

    /// The layouts of that program on one target.
    fn layouts(target: Target) -> Layouts {
        match Layouts::new(&program(), target) {
            Ok(found) => found,
            Err(error) => panic!("the program has no layout: {error}"),
        }
    }

    /// What one C type crosses as.
    fn crossed(ctype: CType) -> Crossing {
        let found = crossing(&program(), &layouts(Target::Arm64Apple), ctype);
        match found {
            Ok(found) => found,
            Err(error) => panic!("{ctype:?} does not cross: {error}"),
        }
    }

    #[test]
    fn a_leaf_and_an_int_cross_on_their_own() {
        for ctype in [CType::Leaf(Ty::I64), CType::Leaf(Ty::Ptr), CType::Int] {
            assert_eq!(crossed(ctype).pass, Pass::Direct, "{ctype:?}");
            assert!(crossed(ctype).leaves.is_empty());
        }
        // A variant with no field is the word of its tag.
        assert_eq!(
            crossed(CType::Leaf(Ty::Variant(VariantId::new(0)))).pass,
            Pass::Direct
        );
    }

    #[test]
    fn a_struct_crosses_in_words_up_to_two_and_through_memory_above() {
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(0))).pass,
            Pass::Words(1)
        );
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(1))).pass,
            Pass::Words(2)
        );
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(2))).pass,
            Pass::Memory { size: 24 }
        );
    }

    #[test]
    fn a_struct_with_no_field_does_not_cross() {
        let found = crossing(
            &program(),
            &layouts(Target::Arm64Apple),
            CType::Struct(LayoutId::new(3)),
        );
        assert_eq!(found, Err(AbiError::EmptyStruct("Unit".to_string())));
        assert!(
            AbiError::EmptyStruct("Unit".to_string())
                .to_string()
                .contains("Unit")
        );
    }

    #[test]
    fn an_id_the_program_does_not_have_is_answered() {
        let found = crossing(
            &program(),
            &layouts(Target::Arm64Apple),
            CType::Struct(LayoutId::new(40)),
        );
        assert!(matches!(found, Err(AbiError::Broken(_))), "{found:?}");
        let found = crossing(
            &program(),
            &layouts(Target::Arm64Apple),
            CType::Leaf(Ty::Variant(VariantId::new(40))),
        );
        assert!(matches!(found, Err(AbiError::Broken(_))), "{found:?}");
    }

    #[test]
    fn a_word_keeps_what_sits_at_its_offset() {
        // `Two` is a word and then an address.
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(1))).words,
            vec![Word::Int, Word::Pointer]
        );
        // A nested struct is flattened, as C flattens it.
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(4))).words,
            vec![Word::Int, Word::Pointer]
        );
        // Two addresses: `clang` writes a pointer array on arm64 for this one.
        let both = crossed(CType::Struct(LayoutId::new(5)));
        assert_eq!(both.words, vec![Word::Pointer, Word::Pointer]);
        assert!(both.all_pointers);
        assert!(!crossed(CType::Struct(LayoutId::new(1))).all_pointers);
    }

    #[test]
    fn a_variant_with_fields_crosses_as_its_tag_and_its_payload() {
        let option = crossed(CType::Leaf(Ty::Variant(VariantId::new(1))));
        assert_eq!(option.pass, Pass::Words(2));
        // The tag is one byte, and the word it is in holds nothing else.
        assert_eq!(option.words, vec![Word::Short(1), Word::Int]);
        assert_eq!(
            option.leaves,
            vec![LeafPlace {
                offset: 0,
                ty: Ty::Variant(VariantId::new(1))
            }]
        );
        // The constructors disagree on the payload word, so the first of them
        // is what the word is, as the first member of a C union is. The tag
        // is one byte, alone in the first word.
        let either = crossed(CType::Leaf(Ty::Variant(VariantId::new(2))));
        assert_eq!(either.words, vec![Word::Short(1), Word::Int]);
        let swapped = crossed(CType::Leaf(Ty::Variant(VariantId::new(3))));
        assert_eq!(swapped.words, vec![Word::Short(1), Word::Pointer]);
        // A variant always has its tag, so it is never all addresses.
        assert!(!swapped.all_pointers);
    }

    #[test]
    fn the_leaves_of_a_struct_come_out_where_they_sit() {
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(4))).leaves,
            vec![
                LeafPlace {
                    offset: 0,
                    ty: Ty::I64
                },
                LeafPlace {
                    offset: 8,
                    ty: Ty::Ptr
                },
            ]
        );
        assert_eq!(
            crossed(CType::Struct(LayoutId::new(2))).leaves.len(),
            3,
            "three words are three leaves"
        );
    }

    /// A symbol of the program above.
    fn symbol(params: Vec<CType>, result: Option<CType>) -> Symbol {
        Symbol {
            name: "f".to_string(),
            params,
            variadic: false,
            result,
        }
    }

    /// How a symbol crosses on one target.
    fn abi(target: Target, symbol: &Symbol) -> SymbolAbi {
        match classify(&program(), &layouts(target), target, symbol) {
            Ok(found) => found,
            Err(error) => panic!("`{}` does not cross: {error}", symbol.name),
        }
    }

    #[test]
    fn a_struct_that_does_not_fit_the_registers_goes_through_memory() {
        // Five words and a two word struct: one register is free and two are
        // wanted, so the struct goes through memory and takes none.
        let two = CType::Struct(LayoutId::new(1));
        let mut params = vec![CType::Leaf(Ty::I64); 5];
        params.push(two);
        let found = abi(Target::X8664Linux, &symbol(params, None));
        assert_eq!(found.params.last(), Some(&Pass::Memory { size: 16 }));
        // On arm64 nothing is counted.
        let mut params = vec![CType::Leaf(Ty::I64); 5];
        params.push(two);
        let found = abi(Target::Arm64Apple, &symbol(params, None));
        assert_eq!(found.params.last(), Some(&Pass::Words(2)));
    }

    /// How a symbol crosses, with what each parameter holds.
    fn crossings_of(target: Target, symbol: &Symbol) -> Crossings {
        match crossings(&program(), &layouts(target), target, symbol) {
            Ok(found) => found,
            Err(error) => panic!("`{}` does not cross: {error}", symbol.name),
        }
    }

    #[test]
    fn a_one_word_struct_with_no_register_free_stays_one_word_and_is_a_plain_i64() {
        // `clang` lets one eightbyte land on the stack as an integer and does
        // not go through `byval`, so the pass does not change; only the type of
        // its word does, and an address becomes a word there too.
        let address = CType::Struct(LayoutId::new(6));
        let mut params = vec![CType::Leaf(Ty::I64); 6];
        params.push(address);
        let found = crossings_of(Target::X8664Linux, &symbol(params, None));
        assert_eq!(found.abi.params.last(), Some(&Pass::Words(1)));
        let last = found.params.last().expect("the struct");
        assert!(last.on_stack);
        assert_eq!(last.words, vec![Word::Pointer], "what sits there is a ptr");
        assert_eq!(
            parameter_words(Target::X8664Linux, last),
            vec![Word::Int],
            "and it crosses as a word all the same"
        );
        assert_eq!(
            struct_parameters(Target::X8664Linux, Pass::Words(1), last),
            vec!["i64 noundef".to_string()]
        );
    }

    #[test]
    fn a_one_word_struct_that_finds_a_register_keeps_the_type_of_its_word() {
        let address = CType::Struct(LayoutId::new(6));
        let mut params = vec![CType::Leaf(Ty::I64); 5];
        params.push(address);
        let found = crossings_of(Target::X8664Linux, &symbol(params.clone(), None));
        let last = found.params.last().expect("the struct");
        assert!(!last.on_stack);
        assert_eq!(
            struct_parameters(Target::X8664Linux, Pass::Words(1), last),
            vec!["ptr noundef".to_string()]
        );
        // The address of a result through memory takes the register that one
        // was going to have, and then the same parameter list ends on the
        // stack.
        let three = CType::Struct(LayoutId::new(2));
        let found = crossings_of(Target::X8664Linux, &symbol(params.clone(), Some(three)));
        let last = found.params.last().expect("the struct");
        assert!(last.on_stack);
        assert_eq!(found.abi.params.last(), Some(&Pass::Words(1)));
        // Nothing is counted on arm64, so nothing lands on the stack there.
        let found = crossings_of(Target::Arm64Apple, &symbol(params, Some(three)));
        let last = found.params.last().expect("the struct");
        assert!(!last.on_stack);
        assert_eq!(
            struct_parameters(Target::Arm64Apple, Pass::Words(1), last),
            vec!["ptr noundef".to_string()]
        );
    }

    #[test]
    fn a_direct_argument_after_a_struct_that_did_not_fit_still_takes_a_register() {
        // Four words, then two structs of two words: the first takes the last
        // two registers, the second does not fit.
        let two = CType::Struct(LayoutId::new(1));
        let mut params = vec![CType::Leaf(Ty::I64); 4];
        params.extend([two, two, CType::Leaf(Ty::I64)]);
        let found = abi(Target::X8664Linux, &symbol(params, None));
        assert_eq!(
            found.params,
            vec![
                Pass::Direct,
                Pass::Direct,
                Pass::Direct,
                Pass::Direct,
                Pass::Words(2),
                Pass::Memory { size: 16 },
                Pass::Direct,
            ]
        );
    }

    #[test]
    fn a_result_through_memory_takes_the_first_register() {
        // Two words and two structs of two words are six registers, and the
        // address of the result is a seventh: the second struct does not fit.
        let two = CType::Struct(LayoutId::new(1));
        let three = CType::Struct(LayoutId::new(2));
        let mut params = vec![CType::Leaf(Ty::I64); 2];
        params.extend([two, two]);
        let found = abi(Target::X8664Linux, &symbol(params.clone(), Some(three)));
        assert_eq!(found.result, Some(Pass::Memory { size: 24 }));
        assert_eq!(
            found.params.get(2..),
            Some([Pass::Words(2), Pass::Memory { size: 16 }].as_slice())
        );
        // Without the address of a result the second struct fits as well.
        let found = abi(Target::X8664Linux, &symbol(params, None));
        assert_eq!(
            found.params.get(2..),
            Some([Pass::Words(2), Pass::Words(2)].as_slice())
        );
    }

    #[test]
    fn the_text_of_a_pass_follows_the_target() {
        let two = crossed(CType::Struct(LayoutId::new(1)));
        assert_eq!(
            struct_parameters(Target::X8664Linux, Pass::Words(2), &two),
            vec!["i64 noundef".to_string(), "ptr noundef".to_string()]
        );
        assert_eq!(
            struct_parameters(Target::Arm64Apple, Pass::Words(2), &two),
            vec!["[2 x i64] noundef".to_string()]
        );
        let both = crossed(CType::Struct(LayoutId::new(5)));
        assert_eq!(
            struct_parameters(Target::Arm64Apple, Pass::Words(2), &both),
            vec!["[2 x ptr] noundef".to_string()]
        );
        let three = crossed(CType::Struct(LayoutId::new(2)));
        assert_eq!(
            struct_parameters(Target::X8664Linux, Pass::Memory { size: 24 }, &three),
            vec!["ptr noundef byval([3 x i64]) align 8".to_string()]
        );
        assert_eq!(
            struct_parameters(Target::Arm64Apple, Pass::Memory { size: 24 }, &three),
            vec!["ptr noundef".to_string()]
        );
        assert_eq!(sret_parameter(24, 8), "ptr sret([3 x i64]) align 8");
        assert_eq!(sret_parameter(20, 4), "ptr sret([3 x i64]) align 4");
    }

    #[test]
    fn a_result_in_words_is_a_struct_on_one_target_and_an_array_on_the_other() {
        let two = crossed(CType::Struct(LayoutId::new(1)));
        assert_eq!(
            struct_result(Target::X8664Linux, Pass::Words(2), &two).as_deref(),
            Some("{ i64, ptr }")
        );
        assert_eq!(
            struct_result(Target::Arm64Apple, Pass::Words(2), &two).as_deref(),
            Some("[2 x i64]")
        );
        // A result of two addresses is still a word array on arm64.
        let both = crossed(CType::Struct(LayoutId::new(5)));
        assert_eq!(
            struct_result(Target::Arm64Apple, Pass::Words(2), &both).as_deref(),
            Some("[2 x i64]")
        );
        assert_eq!(
            struct_result(Target::X8664Linux, Pass::Words(2), &both).as_deref(),
            Some("{ ptr, ptr }")
        );
        let one = crossed(CType::Struct(LayoutId::new(0)));
        assert_eq!(
            struct_result(Target::Arm64Apple, Pass::Words(1), &one).as_deref(),
            Some("i64")
        );
        assert_eq!(
            struct_result(Target::X8664Linux, Pass::Memory { size: 24 }, &one),
            None
        );
    }

    #[test]
    fn a_block_of_memory_is_as_many_words_as_it_holds() {
        assert_eq!(words_in(8), 1);
        assert_eq!(words_in(24), 3);
        assert_eq!(block_type(16), "[2 x i64]");
        // A struct that ends inside a word takes that word whole.
        assert_eq!(words_in(3), 1);
        assert_eq!(words_in(12), 2);
        assert_eq!(block_type(9), "[2 x i64]");
    }

    /// A program of structs and variants whose leaves are narrower than a
    /// word, and what one of its C types crosses as on a target.
    fn narrow(target: Target, name: &str) -> Crossing {
        let leaf = |name: &str, fields: Vec<Lay>| StructDef {
            name: name.to_string(),
            fields,
        };
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let mut program = Program::new();
        program.layouts = vec![
            leaf("Three", vec![Lay::array(Lay::Leaf(Ty::I8), 3)]),
            leaf("Mixed", vec![Lay::Leaf(Ty::I8), Lay::Leaf(Ty::I16)]),
            leaf(
                "Twelve",
                vec![Lay::Leaf(Ty::I8), Lay::Leaf(Ty::I32), Lay::Leaf(Ty::I16)],
            ),
            leaf("Nine", vec![Lay::Leaf(Ty::I8), Lay::Leaf(Ty::I64)]),
            leaf("Twenty", vec![Lay::array(Lay::Leaf(Ty::I32), 5)]),
            leaf("Held", vec![Lay::Leaf(Ty::I16), Lay::Leaf(Ty::Ptr)]),
        ];
        program.variants = vec![
            VariantDef {
                name: "Narrower".to_string(),
                ctors: vec![ctor("small", vec![Ty::I8]), ctor("half", vec![Ty::I32])],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Packed".to_string(),
                ctors: vec![
                    ctor("pair", vec![Ty::I8, Ty::I32]),
                    ctor("short", vec![Ty::I16]),
                ],
                untagged: false,
                tagged: None,
            },
        ];
        let ctype = match program.layouts.iter().position(|def| def.name == name) {
            Some(place) => CType::Struct(LayoutId::new(place as u32)),
            None => {
                let place = program
                    .variants
                    .iter()
                    .position(|def| def.name == name)
                    .expect("a type of the program");
                CType::Leaf(Ty::Variant(VariantId::new(place as u32)))
            }
        };
        let layouts = Layouts::new(&program, target).expect("the program has a layout");
        match crossing(&program, &layouts, ctype) {
            Ok(found) => found,
            Err(error) => panic!("{name} does not cross: {error}"),
        }
    }

    #[test]
    fn a_word_of_a_struct_of_narrow_leaves_is_as_wide_as_what_it_holds() {
        let linux = Target::X8664Linux;
        // Three bytes are an integer of three bytes.
        assert_eq!(narrow(linux, "Three").words, vec![Word::Short(3)]);
        assert_eq!(narrow(linux, "Three").pass, Pass::Words(1));
        // A byte with more after it in its word is not the type of the word.
        assert_eq!(narrow(linux, "Mixed").words, vec![Word::Short(4)]);
        // The second word holds sixteen bits and nothing after them.
        assert_eq!(
            narrow(linux, "Twelve").words,
            vec![Word::Int, Word::Short(2)]
        );
        // A byte alone in its word is the type of the word.
        assert_eq!(narrow(linux, "Nine").words, vec![Word::Short(1), Word::Int]);
        assert_eq!(
            narrow(linux, "Held").words,
            vec![Word::Short(2), Word::Pointer]
        );
        assert_eq!(Word::Short(3).text(), "i24");
        // Twenty bytes go through memory, with the alignment of their leaves.
        let twenty = narrow(linux, "Twenty");
        assert_eq!(twenty.pass, Pass::Memory { size: 20 });
        assert_eq!(twenty.align, 4);
    }

    #[test]
    fn a_small_struct_is_whole_words_as_an_argument_of_arm64_and_its_size_as_a_result() {
        let apple = Target::Arm64Apple;
        let three = narrow(apple, "Three");
        assert_eq!(parameter_words(apple, &three), vec![Word::Int]);
        assert_eq!(result_words(apple, &three), vec![Word::Short(3)]);
        assert_eq!(
            struct_result(apple, Pass::Words(1), &three).as_deref(),
            Some("i24")
        );
        let twelve = narrow(apple, "Twelve");
        assert_eq!(
            struct_parameters(apple, Pass::Words(2), &twelve),
            vec!["[2 x i64] noundef".to_string()]
        );
        assert_eq!(
            struct_result(apple, Pass::Words(2), &twelve).as_deref(),
            Some("[2 x i64]")
        );
        // On x86-64 an argument and a result are the same words.
        let linux = Target::X8664Linux;
        let twelve = narrow(linux, "Twelve");
        assert_eq!(
            struct_parameters(linux, Pass::Words(2), &twelve),
            vec!["i64 noundef".to_string(), "i16 noundef".to_string()]
        );
        assert_eq!(
            struct_result(linux, Pass::Words(2), &twelve).as_deref(),
            Some("{ i64, i16 }")
        );
    }

    #[test]
    fn the_payload_of_a_variant_is_the_word_of_the_constructor_c_keeps_its_union_as() {
        let linux = Target::X8664Linux;
        // The constructor of the largest alignment is the union: an `i32`
        // at 4, after a tag of one byte, so the whole is one word.
        assert_eq!(narrow(linux, "Narrower").words, vec![Word::Int]);
        // The tag and the byte of `pair` share the first word; its `i32` is
        // the four bytes of the second.
        assert_eq!(
            narrow(linux, "Packed").words,
            vec![Word::Int, Word::Short(4)]
        );
    }

    #[test]
    fn a_small_struct_with_no_register_free_lands_as_an_integer_of_its_size() {
        let mut found = narrow(Target::X8664Linux, "Three");
        found.on_stack = true;
        assert_eq!(
            parameter_words(Target::X8664Linux, &found),
            vec![Word::Short(3)]
        );
        let mut found = narrow(Target::X8664Linux, "Held");
        assert_eq!(found.pass, Pass::Words(2));
        found.on_stack = false;
        assert_eq!(
            parameter_words(Target::X8664Linux, &found),
            vec![Word::Short(2), Word::Pointer]
        );
    }
}
