//! The runtime IR: what is left of a program once everything erased is gone.
//! It is first order, monomorphic, and in SSA form with block parameters.
//!
//! A record is its fields: the RIR has no record values, only leaves. Struct
//! layouts exist for memory alone.

use std::collections::BTreeMap;
use std::num::NonZeroU32;

pub mod build;
pub mod float;
pub mod int;
pub mod interp;
pub mod parse;
pub mod print;
pub mod vector;
pub mod verify;

/// Makes one `NonZeroU32` newtype for each name it is given. The number is the
/// index plus one, so zero is free for the niche.
macro_rules! define_id {
    ($($(#[$note:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$note])*
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(NonZeroU32);

            impl $name {
                /// The id of the thing that sits at `index` in its vector.
                pub fn new(index: u32) -> Self {
                    // A program never has `u32::MAX` of anything, so the
                    // saturation below is not reachable; it only keeps this
                    // total.
                    let number = index.saturating_add(1);
                    $name(NonZeroU32::new(number).unwrap_or(NonZeroU32::MAX))
                }

                /// The index of the thing in its vector.
                pub fn index(self) -> u32 {
                    self.0.get() - 1
                }
            }
        )+
    };
}

define_id! {
    /// A function of the program.
    FuncId,
    /// A block of one function. It indexes `Function::blocks`.
    BlockId,
    /// A value of one function. Values are numbered inside their function.
    ValueId,
    /// A variant type of the program.
    VariantId,
    /// A layout of the program: a leaf or a struct.
    LayoutId,
    /// A C function the program calls.
    SymbolId,
    /// A string constant of the program.
    StringId,
    /// A constant of the program in read-only static data.
    DataId,
    /// A declared value of the program: a data symbol it does not define.
    DeclaredId,
}

/// A runtime type: a fixed integer of one of four widths, a float of one
/// of two, a vector of integers, a byte of memory, an address, a code
/// address, or a variant. An integer has a width and no sign: the sign is in
/// the instruction that reads it (`lang.md` 2.11 and 5). So has a lane of a
/// vector.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ty {
    /// A 64 bit fixed integer.
    I64,
    /// A 32 bit fixed integer.
    I32,
    /// A 16 bit fixed integer.
    I16,
    /// An 8 bit fixed integer: a number, and never a piece of an address.
    I8,
    /// A binary32 float of IEEE-754, `f32`: its bits are those of an `I32`.
    F32,
    /// A binary64 float of IEEE-754, `f64`: its bits are those of an `I64`.
    F64,
    /// A vector: a count of lanes, each an integer of one width.
    Vector(VectorTy),
    /// One byte of memory: a number, or one byte of an address (`lang.md`
    /// 2.10). Nothing computes with it; it is read, written, and turned into
    /// its number.
    Byte,
    /// An address in memory.
    Ptr,
    /// The address of a function.
    Code,
    /// A value of a variant type.
    Variant(VariantId),
}

impl Ty {
    /// The four integer types, from the narrowest.
    pub const INTEGERS: [Ty; 4] = [Ty::I8, Ty::I16, Ty::I32, Ty::I64];

    /// How many bits an integer type has, or `None` for a type that is no
    /// integer.
    pub fn bits(self) -> Option<u32> {
        match self {
            Ty::I8 => Some(8),
            Ty::I16 => Some(16),
            Ty::I32 => Some(32),
            Ty::I64 => Some(64),
            Ty::F32 | Ty::F64 | Ty::Vector(_) | Ty::Byte | Ty::Ptr | Ty::Code | Ty::Variant(_) => {
                None
            }
        }
    }

    /// True for one of the four integer types.
    pub fn is_integer(self) -> bool {
        self.bits().is_some()
    }

    /// The integer type of that many bits, if there is one.
    pub fn of_bits(bits: u32) -> Option<Ty> {
        Ty::INTEGERS.into_iter().find(|ty| ty.bits() == Some(bits))
    }

    /// How the text form writes an integer type, or `None` for a type that
    /// is no integer.
    pub fn integer_text(self) -> Option<&'static str> {
        match self {
            Ty::I8 => Some("i8"),
            Ty::I16 => Some("i16"),
            Ty::I32 => Some("i32"),
            Ty::I64 => Some("i64"),
            Ty::F32 | Ty::F64 | Ty::Vector(_) | Ty::Byte | Ty::Ptr | Ty::Code | Ty::Variant(_) => {
                None
            }
        }
    }

    /// The integer type of the same bits as a float type, or `None` for a
    /// type that is no float.
    pub fn float_bits(self) -> Option<Ty> {
        match self {
            Ty::F32 => Some(Ty::I32),
            Ty::F64 => Some(Ty::I64),
            _ => None,
        }
    }

    /// True for one of the two float types.
    pub fn is_float(self) -> bool {
        self.float_bits().is_some()
    }

    /// The integer type the text form writes so, if it is one.
    pub fn of_integer_text(text: &str) -> Option<Ty> {
        Ty::INTEGERS
            .into_iter()
            .find(|ty| ty.integer_text() == Some(text))
    }

    /// The vector type it is, or `None` for a type that is no vector.
    pub fn vector(self) -> Option<VectorTy> {
        match self {
            Ty::Vector(vector) => Some(vector),
            _ => None,
        }
    }
}

/// The type of a vector: `count` lanes, each an integer of the width of
/// `lane`, with no space between them, lane 0 at the lowest address, and at
/// an alignment of its size up to 16 bytes (`lang.md` 5). The count is a
/// power of two from 2 to 64, so the size is one too and every target lays
/// it out the same way.
/// Nothing else can be made: [`VectorTy::new`] refuses it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct VectorTy {
    /// The bits of one lane: 8, 16, 32 or 64.
    lane: u8,
    /// How many lanes.
    count: u8,
}

impl VectorTy {
    /// The counts of lanes a vector may have.
    pub const COUNTS: [u32; 6] = [2, 4, 8, 16, 32, 64];

    /// The vector of `count` lanes of the integer type `lane`, or `None`
    /// when `lane` is no integer or `count` is none of [`VectorTy::COUNTS`].
    pub fn new(lane: Ty, count: u32) -> Option<VectorTy> {
        let bits = u8::try_from(lane.bits()?).ok()?;
        if !VectorTy::COUNTS.contains(&count) {
            return None;
        }
        Some(VectorTy {
            lane: bits,
            count: u8::try_from(count).ok()?,
        })
    }

    /// Every vector type, by lane from the narrowest, then by count.
    pub fn all() -> impl Iterator<Item = VectorTy> {
        Ty::INTEGERS.into_iter().flat_map(|lane| {
            VectorTy::COUNTS
                .into_iter()
                .filter_map(move |count| VectorTy::new(lane, count))
        })
    }

    /// The integer type of one lane.
    pub fn lane(self) -> Ty {
        Ty::of_bits(u32::from(self.lane)).unwrap_or(Ty::I64)
    }

    /// The bits of one lane.
    pub fn lane_bits(self) -> u32 {
        u32::from(self.lane)
    }

    /// How many lanes.
    pub fn count(self) -> u32 {
        u32::from(self.count)
    }

    /// The size in bytes.
    pub fn size(self) -> u64 {
        u64::from(self.count) * u64::from(self.lane / 8)
    }

    /// The alignment in bytes: the size, up to the 16 bytes `malloc` gives
    /// on both targets, so a block of the heap holds any vector at its
    /// alignment (`lang.md` 5).
    pub fn align(self) -> u64 {
        self.size().min(16)
    }

    /// How the text form writes it: the lane, `x` and the count, as `i32x4`.
    pub fn text(self) -> String {
        format!("i{}x{}", self.lane, self.count)
    }

    /// What a word of the text form says of a vector type: `None` when it
    /// is not written as one, an integer type, `x` and digits; and the type,
    /// or why there is none, when it is.
    pub fn of_text(word: &str) -> Option<Result<VectorTy, String>> {
        let (lane, count) = word.split_once('x')?;
        let lane = Ty::of_integer_text(lane)?;
        if count.is_empty() || !count.bytes().all(|byte| byte.is_ascii_digit()) {
            return None;
        }
        let made = count
            .parse::<u32>()
            .ok()
            .and_then(|count| VectorTy::new(lane, count));
        Some(made.ok_or_else(|| {
            format!("a vector has 2, 4, 8, 16, 32 or 64 lanes, and `{word}` has not")
        }))
    }
}

/// What a proof says of an `add`, a `truncated_difference` or a `mul` of two integers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Wrap {
    /// Nothing: the result is the value modulo two to the width.
    May,
    /// The result fits, read as unsigned numbers.
    NotUnsigned,
    /// The result fits, read as signed numbers.
    NotSigned,
}

/// What an [`Op::Int`] computes of two integers of one width. The sign is
/// here and not in the type (`lang.md` 2.12 and 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IntOp {
    /// `a + b`.
    Add(Wrap),
    /// `a - b`.
    Sub(Wrap),
    /// `a * b`.
    Mul(Wrap),
    /// `a / b`, of two unsigned numbers. A proof says `b` is not zero.
    DivUnsigned,
    /// `a / b`, of two signed numbers, rounded towards zero. A proof says
    /// `b` is not zero and the quotient fits.
    DivSigned,
    /// `a % b`, of two unsigned numbers. A proof says `b` is not zero.
    RemUnsigned,
    /// `a % b`, of two signed numbers, with the sign of `a`. A proof says
    /// `b` is not zero and the quotient fits.
    RemSigned,
    /// `a & b`.
    And,
    /// `a | b`.
    Or,
    /// `a ^ b`.
    Xor,
    /// `a << b`. A proof says `b`, read unsigned, is below the width.
    ShiftLeft,
    /// `a >> b` with zeroes from above. A proof says `b`, read unsigned, is
    /// below the width.
    ShiftRightLogical,
    /// `a >> b` with the sign from above. A proof says `b`, read unsigned,
    /// is below the width.
    ShiftRightArithmetic,
    /// The lesser of two unsigned numbers.
    MinUnsigned,
    /// The lesser of two signed numbers.
    MinSigned,
    /// The greater of two unsigned numbers.
    MaxUnsigned,
    /// The greater of two signed numbers.
    MaxSigned,
    /// The bits of `a` turned left by `b`, read unsigned, modulo the width.
    RotateLeft,
    /// The bits of `a` turned right by `b`, read unsigned, modulo the width.
    RotateRight,
}

impl IntOp {
    /// Every operation, in the order above.
    pub const ALL: [IntOp; 25] = [
        IntOp::Add(Wrap::May),
        IntOp::Add(Wrap::NotUnsigned),
        IntOp::Add(Wrap::NotSigned),
        IntOp::Sub(Wrap::May),
        IntOp::Sub(Wrap::NotUnsigned),
        IntOp::Sub(Wrap::NotSigned),
        IntOp::Mul(Wrap::May),
        IntOp::Mul(Wrap::NotUnsigned),
        IntOp::Mul(Wrap::NotSigned),
        IntOp::DivUnsigned,
        IntOp::DivSigned,
        IntOp::RemUnsigned,
        IntOp::RemSigned,
        IntOp::And,
        IntOp::Or,
        IntOp::Xor,
        IntOp::ShiftLeft,
        IntOp::ShiftRightLogical,
        IntOp::ShiftRightArithmetic,
        IntOp::MinUnsigned,
        IntOp::MinSigned,
        IntOp::MaxUnsigned,
        IntOp::MaxSigned,
        IntOp::RotateLeft,
        IntOp::RotateRight,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            IntOp::Add(Wrap::May) => "add",
            IntOp::Add(Wrap::NotUnsigned) => "addnuw",
            IntOp::Add(Wrap::NotSigned) => "addnsw",
            IntOp::Sub(Wrap::May) => "sub",
            IntOp::Sub(Wrap::NotUnsigned) => "subnuw",
            IntOp::Sub(Wrap::NotSigned) => "subnsw",
            IntOp::Mul(Wrap::May) => "mul",
            IntOp::Mul(Wrap::NotUnsigned) => "mulnuw",
            IntOp::Mul(Wrap::NotSigned) => "mulnsw",
            IntOp::DivUnsigned => "udiv",
            IntOp::DivSigned => "sdiv",
            IntOp::RemUnsigned => "urem",
            IntOp::RemSigned => "srem",
            IntOp::And => "and",
            IntOp::Or => "or",
            IntOp::Xor => "xor",
            IntOp::ShiftLeft => "shl",
            IntOp::ShiftRightLogical => "lshr",
            IntOp::ShiftRightArithmetic => "ashr",
            IntOp::MinUnsigned => "umin",
            IntOp::MinSigned => "smin",
            IntOp::MaxUnsigned => "umax",
            IntOp::MaxSigned => "smax",
            IntOp::RotateLeft => "rotl",
            IntOp::RotateRight => "rotr",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<IntOp> {
        IntOp::ALL.into_iter().find(|op| op.text() == text)
    }

    /// True when it acts on each lane of two vectors: every operation but a
    /// division, a remainder, and an `add`, a `truncated_difference` or a `mul` a proof says
    /// does not wrap. A lane wraps, and no lane divides.
    pub fn on_vectors(self) -> bool {
        match self {
            IntOp::Add(wrap) | IntOp::Sub(wrap) | IntOp::Mul(wrap) => wrap == Wrap::May,
            IntOp::DivUnsigned | IntOp::DivSigned | IntOp::RemUnsigned | IntOp::RemSigned => false,
            IntOp::And
            | IntOp::Or
            | IntOp::Xor
            | IntOp::ShiftLeft
            | IntOp::ShiftRightLogical
            | IntOp::ShiftRightArithmetic
            | IntOp::MinUnsigned
            | IntOp::MinSigned
            | IntOp::MaxUnsigned
            | IntOp::MaxSigned
            | IntOp::RotateLeft
            | IntOp::RotateRight => true,
        }
    }
}

/// What an [`Op::IntUnary`] computes of one integer. None reads a sign.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum UnaryOp {
    /// Every bit flipped.
    Not,
    /// How many bits are ones.
    Popcount,
    /// How many zeros stand above the highest one: the width at zero.
    LeadingZeros,
    /// How many zeros stand below the lowest one: the width at zero.
    TrailingZeros,
    /// The bytes in the other order. Of one byte it is that byte.
    SwapBytes,
    /// The bits in the other order.
    ReverseBits,
}

impl UnaryOp {
    /// Every operation, in the order above.
    pub const ALL: [UnaryOp; 6] = [
        UnaryOp::Not,
        UnaryOp::Popcount,
        UnaryOp::LeadingZeros,
        UnaryOp::TrailingZeros,
        UnaryOp::SwapBytes,
        UnaryOp::ReverseBits,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            UnaryOp::Not => "not",
            UnaryOp::Popcount => "ctpop",
            UnaryOp::LeadingZeros => "ctlz",
            UnaryOp::TrailingZeros => "cttz",
            UnaryOp::SwapBytes => "bswap",
            UnaryOp::ReverseBits => "bitreverse",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<UnaryOp> {
        UnaryOp::ALL.into_iter().find(|op| op.text() == text)
    }
}

/// What an [`Op::IntWide`] computes of unsigned integers of one width: a
/// result of twice the width, as its low word and its high word.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum WideOp {
    /// `a * b`: the low word and the high word of the product.
    MulWide,
    /// `a + b + carry`: the sum modulo the width, and the carry out. A proof
    /// says `carry` is 0 or 1.
    AddCarry,
    /// `a - b - borrow`: the difference modulo the width, and the borrow
    /// out. A proof says `borrow` is 0 or 1.
    SubBorrow,
}

impl WideOp {
    /// Every operation, in the order above.
    pub const ALL: [WideOp; 3] = [WideOp::MulWide, WideOp::AddCarry, WideOp::SubBorrow];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            WideOp::MulWide => "mulwide",
            WideOp::AddCarry => "addcarry",
            WideOp::SubBorrow => "subborrow",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<WideOp> {
        WideOp::ALL.into_iter().find(|op| op.text() == text)
    }

    /// True when it takes a carry or a borrow after its two operands.
    pub fn carries(self) -> bool {
        self != WideOp::MulWide
    }
}

/// What an [`Op::IntChecked`] computes, when its operands allow it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CheckedOp {
    /// `a + b`, when the sum fits.
    Add,
    /// `a - b`, when the difference fits.
    Sub,
    /// `a * b`, when the product fits.
    Mul,
    /// `a / b`, when `b` is not zero and the quotient fits.
    Div,
    /// `a % b`, when `b` is not zero and the quotient fits.
    Rem,
    /// `a << b`, when `b`, read unsigned, is below the width. The sign
    /// changes nothing.
    ShiftLeft,
    /// `a >> b`, when `b`, read unsigned, is below the width: logical on
    /// unsigned numbers, arithmetic on signed ones.
    ShiftRight,
}

impl CheckedOp {
    /// Every operation, in the order above.
    pub const ALL: [CheckedOp; 7] = [
        CheckedOp::Add,
        CheckedOp::Sub,
        CheckedOp::Mul,
        CheckedOp::Div,
        CheckedOp::Rem,
        CheckedOp::ShiftLeft,
        CheckedOp::ShiftRight,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            CheckedOp::Add => "add",
            CheckedOp::Sub => "sub",
            CheckedOp::Mul => "mul",
            CheckedOp::Div => "div",
            CheckedOp::Rem => "rem",
            CheckedOp::ShiftLeft => "shl",
            CheckedOp::ShiftRight => "shr",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<CheckedOp> {
        CheckedOp::ALL.into_iter().find(|op| op.text() == text)
    }
}

/// What an [`Op::IntCompare`] asks of two integers of one width.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Compare {
    /// `a < b`, of two unsigned numbers.
    LessUnsigned,
    /// `a < b`, of two signed numbers.
    LessSigned,
    /// `a <= b`, of two unsigned numbers.
    LessEqualUnsigned,
    /// `a <= b`, of two signed numbers.
    LessEqualSigned,
    /// `a == b`.
    Equal,
    /// `a != b`.
    NotEqual,
}

impl Compare {
    /// Every comparison, in the order above.
    pub const ALL: [Compare; 6] = [
        Compare::LessUnsigned,
        Compare::LessSigned,
        Compare::LessEqualUnsigned,
        Compare::LessEqualSigned,
        Compare::Equal,
        Compare::NotEqual,
    ];

    /// How the text form writes it, which is how LLVM writes its predicate.
    pub fn text(self) -> &'static str {
        match self {
            Compare::LessUnsigned => "ult",
            Compare::LessSigned => "slt",
            Compare::LessEqualUnsigned => "ule",
            Compare::LessEqualSigned => "sle",
            Compare::Equal => "eq",
            Compare::NotEqual => "ne",
        }
    }

    /// The predicate of LLVM that holds where this one does not.
    pub fn negated(self) -> &'static str {
        match self {
            Compare::LessUnsigned => "uge",
            Compare::LessSigned => "sge",
            Compare::LessEqualUnsigned => "ugt",
            Compare::LessEqualSigned => "sgt",
            Compare::Equal => "ne",
            Compare::NotEqual => "eq",
        }
    }

    /// The comparison the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<Compare> {
        Compare::ALL.into_iter().find(|op| op.text() == text)
    }
}

/// What an [`Op::FloatSign`] does to the sign bit of a float. Each changes
/// that bit alone, of a NaN too (`lang.md` 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SignOp {
    /// The sign bit flipped: `fneg`.
    Negate,
    /// The sign bit cleared: `llvm.fabs`.
    Abs,
    /// The sign bit of the second operand: `llvm.copy_sign`.
    CopySign,
}

impl SignOp {
    /// Every operation, in the order above.
    pub const ALL: [SignOp; 3] = [SignOp::Negate, SignOp::Abs, SignOp::CopySign];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            SignOp::Negate => "fneg",
            SignOp::Abs => "fabs",
            SignOp::CopySign => "copysign",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<SignOp> {
        SignOp::ALL.into_iter().find(|op| op.text() == text)
    }

    /// True when it takes a second float, whose sign it reads.
    pub fn binary(self) -> bool {
        self == SignOp::CopySign
    }
}

/// What an [`Op::FloatArith`] computes of floats: the IEEE-754 operation,
/// rounded to the nearest, a tie to the even one, with no flag of LLVM, so
/// nothing is contracted or reassociated (`lang.md` 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatArith {
    /// `fadd`.
    Add,
    /// `fsub`.
    Sub,
    /// `fmul`.
    Mul,
    /// `fdiv`.
    Div,
    /// `llvm.sqrt`, of one float.
    Sqrt,
    /// `llvm.fma`, `a * b + c` rounded once, of three floats.
    Fma,
}

impl FloatArith {
    /// Every operation, in the order above.
    pub const ALL: [FloatArith; 6] = [
        FloatArith::Add,
        FloatArith::Sub,
        FloatArith::Mul,
        FloatArith::Div,
        FloatArith::Sqrt,
        FloatArith::Fma,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            FloatArith::Add => "fadd",
            FloatArith::Sub => "fsub",
            FloatArith::Mul => "fmul",
            FloatArith::Div => "fdiv",
            FloatArith::Sqrt => "sqrt",
            FloatArith::Fma => "fma",
        }
    }

    /// The operation the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<FloatArith> {
        FloatArith::ALL.into_iter().find(|op| op.text() == text)
    }

    /// How many floats it takes.
    pub fn operands(self) -> usize {
        match self {
            FloatArith::Sqrt => 1,
            FloatArith::Fma => 3,
            _ => 2,
        }
    }
}

/// What an [`Op::FloatTest`] asks of the bits of one float.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatTest {
    /// The sign bit is set.
    Negative,
    /// A NaN, quiet or signaling.
    Nan,
    /// An infinity of either sign.
    Infinite,
    /// A zero of either sign.
    Zero,
    /// A subnormal number of either sign.
    Subnormal,
}

impl FloatTest {
    /// Every test, in the order above.
    pub const ALL: [FloatTest; 5] = [
        FloatTest::Negative,
        FloatTest::Nan,
        FloatTest::Infinite,
        FloatTest::Zero,
        FloatTest::Subnormal,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            FloatTest::Negative => "negative",
            FloatTest::Nan => "nan",
            FloatTest::Infinite => "infinite",
            FloatTest::Zero => "zero",
            FloatTest::Subnormal => "subnormal",
        }
    }

    /// The test the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<FloatTest> {
        FloatTest::ALL.into_iter().find(|test| test.text() == text)
    }

    /// The classes of `llvm.is.fpclass` it asks for, or `None` for the sign,
    /// which is no class: signaling and quiet NaN; the two infinities; the
    /// two zeros; the two kinds of subnormal.
    pub fn class_mask(self) -> Option<u32> {
        match self {
            FloatTest::Negative => None,
            FloatTest::Nan => Some(0x3),
            FloatTest::Infinite => Some(0x204),
            FloatTest::Zero => Some(0x60),
            FloatTest::Subnormal => Some(0x90),
        }
    }
}

/// What an [`Op::FloatCompare`] asks of two floats: each is false where
/// either is a NaN, and holds of -0.0 and +0.0 as of two equal numbers.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatCompare {
    /// `a < b`: `fcmp olt`.
    Less,
    /// `a <= b`: `fcmp ole`.
    LessEqual,
    /// `a == b`: `fcmp oeq`.
    Equal,
    /// `a != b`: `fcmp une`, which holds where either is a NaN.
    NotEqual,
}

impl FloatCompare {
    /// Every comparison, in the order above.
    pub const ALL: [FloatCompare; 4] = [
        FloatCompare::Less,
        FloatCompare::LessEqual,
        FloatCompare::Equal,
        FloatCompare::NotEqual,
    ];

    /// How the text form writes it, which is how LLVM writes its predicate.
    pub fn text(self) -> &'static str {
        match self {
            FloatCompare::Less => "olt",
            FloatCompare::LessEqual => "ole",
            FloatCompare::Equal => "oeq",
            FloatCompare::NotEqual => "une",
        }
    }

    /// The predicate of LLVM that holds where this one does not.
    pub fn negated(self) -> &'static str {
        match self {
            FloatCompare::Less => "uge",
            FloatCompare::LessEqual => "ugt",
            FloatCompare::Equal => "une",
            FloatCompare::NotEqual => "oeq",
        }
    }

    /// The comparison the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<FloatCompare> {
        FloatCompare::ALL.into_iter().find(|op| op.text() == text)
    }
}

/// What an [`Op::VectorReduce`] folds the lanes of a vector with. Each is
/// associative and commutative, so the order of the lanes changes nothing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ReduceOp {
    /// The sum, modulo two to the width.
    Add,
    /// Every lane `&`ed.
    And,
    /// Every lane `|`ed.
    Or,
    /// Every lane `^`ed.
    Xor,
    /// The least, read unsigned.
    MinUnsigned,
    /// The least, read signed.
    MinSigned,
    /// The greatest, read unsigned.
    MaxUnsigned,
    /// The greatest, read signed.
    MaxSigned,
}

impl ReduceOp {
    /// Every fold, in the order above.
    pub const ALL: [ReduceOp; 8] = [
        ReduceOp::Add,
        ReduceOp::And,
        ReduceOp::Or,
        ReduceOp::Xor,
        ReduceOp::MinUnsigned,
        ReduceOp::MinSigned,
        ReduceOp::MaxUnsigned,
        ReduceOp::MaxSigned,
    ];

    /// How the text form writes it, which is how the name of its intrinsic
    /// of LLVM does.
    pub fn text(self) -> &'static str {
        match self {
            ReduceOp::Add => "add",
            ReduceOp::And => "and",
            ReduceOp::Or => "or",
            ReduceOp::Xor => "xor",
            ReduceOp::MinUnsigned => "umin",
            ReduceOp::MinSigned => "smin",
            ReduceOp::MaxUnsigned => "umax",
            ReduceOp::MaxSigned => "smax",
        }
    }

    /// The fold the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<ReduceOp> {
        ReduceOp::ALL.into_iter().find(|op| op.text() == text)
    }

    /// The operation on two integers it folds with.
    pub fn int_op(self) -> IntOp {
        match self {
            ReduceOp::Add => IntOp::Add(Wrap::May),
            ReduceOp::And => IntOp::And,
            ReduceOp::Or => IntOp::Or,
            ReduceOp::Xor => IntOp::Xor,
            ReduceOp::MinUnsigned => IntOp::MinUnsigned,
            ReduceOp::MinSigned => IntOp::MinSigned,
            ReduceOp::MaxUnsigned => IntOp::MaxUnsigned,
            ReduceOp::MaxSigned => IntOp::MaxSigned,
        }
    }
}

/// The operation of an update in place: `ReadModifyWrite` of `atomic.lus`, the
/// `atomicrmw` operations of LLVM it lowers to (`lang.md` 4.10).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Rmw {
    /// `add`, which wraps.
    Add,
    /// `sub`, which wraps.
    Sub,
    /// `or`, bit by bit.
    Or,
    /// `and`, bit by bit.
    And,
}

impl Rmw {
    /// Every operation, in the order `atomic.lus` declares them.
    pub const ALL: [Rmw; 4] = [Rmw::Add, Rmw::Sub, Rmw::Or, Rmw::And];

    /// The constructor of `ReadModifyWrite` of `atomic.lus` that names it.
    pub fn constructor(self) -> &'static str {
        match self {
            Rmw::Add => "Sum",
            Rmw::Sub => "Difference",
            Rmw::Or => "Or",
            Rmw::And => "And",
        }
    }

    /// Its name in LLVM, and in the text form after `atomic`.
    pub fn text(self) -> &'static str {
        match self {
            Rmw::Add => "add",
            Rmw::Sub => "sub",
            Rmw::Or => "or",
            Rmw::And => "and",
        }
    }

    /// The value the cell holds after the update of `found` by `by`.
    pub fn apply(self, found: u64, by: u64) -> u64 {
        match self {
            Rmw::Add => found.wrapping_add(by),
            Rmw::Sub => found.wrapping_sub(by),
            Rmw::Or => found | by,
            Rmw::And => found & by,
        }
    }
}

/// The memory order of an atomic instruction: the orders of C11, and the
/// order of an instruction over a sequential cell (`lang.md` 4.10).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Order {
    /// `relaxed`.
    Relaxed,
    /// `acquire`.
    Acquire,
    /// `release`.
    Release,
    /// `acq_rel`.
    AcquireRelease,
    /// `seq_cst`.
    Sequential,
    /// `seq_cst` over a sequential cell, of the `seq_*` instructions: every
    /// access of a sequential cell is in one order with every other, and a
    /// read reads the last write in it, whatever plain access comes between
    /// in a thread (`lang.md` 4.10).
    SequentialCell,
}

impl Order {
    /// Every order, in the order `lang.md` 4.10 declares them.
    pub const ALL: [Order; 6] = [
        Order::Relaxed,
        Order::Acquire,
        Order::Release,
        Order::AcquireRelease,
        Order::Sequential,
        Order::SequentialCell,
    ];

    /// How the text form writes it.
    pub fn text(self) -> &'static str {
        match self {
            Order::Relaxed => "relaxed",
            Order::Acquire => "acquire",
            Order::Release => "release",
            Order::AcquireRelease => "acqrel",
            Order::Sequential => "seqcst",
            Order::SequentialCell => "seqcell",
        }
    }

    /// The order the text form writes so, if it is one.
    pub fn of_text(text: &str) -> Option<Order> {
        Order::ALL.into_iter().find(|order| order.text() == text)
    }

    /// True when a read at this order acquires: `Reads` of `lang.md` 4.10.
    pub fn acquires(self) -> bool {
        matches!(
            self,
            Order::Acquire | Order::AcquireRelease | Order::Sequential | Order::SequentialCell
        )
    }

    /// True for an order of a load, and of the read of a compare and exchange
    /// that found another value: one that releases nothing.
    pub fn of_a_read(self) -> bool {
        matches!(
            self,
            Order::Relaxed | Order::Acquire | Order::Sequential | Order::SequentialCell
        )
    }

    /// True for an order of a store: one that acquires nothing.
    pub fn of_a_write(self) -> bool {
        matches!(
            self,
            Order::Relaxed | Order::Release | Order::Sequential | Order::SequentialCell
        )
    }

    /// True for an order of a fence: every one of C11 but `relaxed`, which
    /// orders nothing. A sequential cell has no fence of its own.
    pub fn of_a_fence(self) -> bool {
        !matches!(self, Order::Relaxed | Order::SequentialCell)
    }
}

/// A type with two constructors or more. It is a value, made by `Make` and
/// taken apart by the `Switch` that ends a block.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VariantDef {
    /// What the variant is called in the text form.
    pub name: String,
    /// Its constructors, in order. The number of a constructor is its index.
    pub ctors: Vec<CtorDef>,
    /// It has no tag: each constructor's fields start at offset 0, and
    /// nothing in its bytes tells which constructor they hold (`lang.md` 5).
    /// It is a layout of memory alone, which no value holds in registers,
    /// and only a constant of static data makes one.
    pub untagged: bool,
    /// The bytes of its tag, 1, 2, 4 or 8, where the definition of its type
    /// fixes them with `#[tagged(W)]`: it then has the tag shape at that
    /// width, and is never a niche (`lang.md` 2.2, 5). `None` takes the
    /// shape and the width `lang.md` 5 chooses.
    pub tagged: Option<u32>,
}

/// One constructor of a variant and the leaves it holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CtorDef {
    /// What the constructor is called in the text form.
    pub name: String,
    /// The leaves it holds, in order.
    pub fields: Vec<Ty>,
    /// What each of its fields holds in memory, when one of them is a struct,
    /// an array, at alignment 1 or a bounded integer: the leaves of these, in
    /// order, are `fields`. The constructor is laid out in memory as a struct
    /// of these (`lang.md` 5), so a leaf of a record sits where the record
    /// puts it, and the niche of a bounded integer is kept. `None` when each
    /// field is its one leaf.
    pub memory: Option<Vec<Lay>>,
}

/// What a place in memory holds: one leaf, a struct that has a name, an
/// array of a fixed count, or one of those at alignment 1.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Lay {
    /// One scalar or one variant.
    Leaf(Ty),
    /// One unsigned integer that the proofs of its record leave only the
    /// values `lo ..= hi` (`lang.md` 5). It is laid out, read, written and
    /// passed as the leaf `of`: only the niche of a type of several
    /// constructors reads the bound. No load assumes it, since a field may
    /// be written before its proof is checked again.
    Bounded {
        /// The integer.
        of: Ty,
        /// The lowest value it holds.
        lo: u128,
        /// The highest value it holds.
        hi: u128,
    },
    /// A struct of the program.
    Struct(LayoutId),
    /// `[T; n]`: `count` elements of `of` in a row, with no gap between them
    /// (`lang.md` section 5).
    Array {
        /// What one element holds.
        of: Box<Lay>,
        /// How many elements there are.
        count: u64,
    },
    /// What `of` holds, the same bytes, at alignment 1: it sits at any
    /// address, and a struct lays it out with no padding before it
    /// (`lang.md` 2.10 and 5).
    Unaligned(Box<Lay>),
}

impl Lay {
    /// An array of `count` elements of `of`.
    pub fn array(of: Lay, count: u64) -> Lay {
        Lay::Array {
            of: Box::new(of),
            count,
        }
    }

    /// What `of` holds, at alignment 1.
    pub fn unaligned(of: Lay) -> Lay {
        Lay::Unaligned(Box::new(of))
    }

    /// The one leaf the place holds, a bounded integer as its integer:
    /// `None` for a struct, an array or what is at alignment 1.
    pub fn leaf(&self) -> Option<Ty> {
        match self {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => Some(*ty),
            Lay::Struct(_) | Lay::Array { .. } | Lay::Unaligned(_) => None,
        }
    }

    /// How many arrays and marks of alignment 1 are written one inside the
    /// other here: `[[i64; 3]; 2]` is two deep, and a leaf or a struct is
    /// zero.
    pub fn array_depth(&self) -> usize {
        let mut lay = self;
        let mut depth = 0usize;
        while let Lay::Array { of, .. } | Lay::Unaligned(of) = lay {
            depth = depth.saturating_add(1);
            lay = of;
        }
        depth
    }

    /// What the place holds under every array and every mark of alignment
    /// 1, a leaf or a struct, and how many of it there are: `[[i64; 3]; 2]`
    /// is `i64` six times. A leaf or a struct is itself once. The count is
    /// `None` when it does not fit in 64 bits.
    pub fn innermost(&self) -> (&Lay, Option<u64>) {
        let mut lay = self;
        let mut times = Some(1u64);
        loop {
            match lay {
                Lay::Array { of, count } => {
                    times = times.and_then(|sofar| sofar.checked_mul(*count));
                    lay = of;
                }
                Lay::Unaligned(of) => lay = of,
                Lay::Leaf(_) | Lay::Bounded { .. } | Lay::Struct(_) => return (lay, times),
            }
        }
    }

    /// True when the place is at alignment 1: it is marked so, or it is an
    /// array of what is.
    pub fn is_unaligned(&self) -> bool {
        let mut lay = self;
        loop {
            match lay {
                Lay::Unaligned(_) => return true,
                Lay::Array { of, .. } => lay = of,
                Lay::Leaf(_) | Lay::Bounded { .. } | Lay::Struct(_) => return false,
            }
        }
    }
}

/// A C struct: its fields in the order they are declared. A nested record
/// stays nested, so it is laid out as the C compiler of the target lays it out.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct StructDef {
    /// What the struct is called in the text form.
    pub name: String,
    /// Its fields, in order.
    pub fields: Vec<Lay>,
}

/// A place in static data: what it holds, and the value of each leaf of it,
/// in the order of the leaves. A constant is read-only: it is the value a
/// `.pointer` of a constant points to (`lang.md` 2.15 and 5). A cell of static
/// memory is written by the program, and holds these values when the
/// program starts (`lang.md` 2.2 and 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DataDef {
    /// What the place holds.
    pub lay: Lay,
    /// The value of each leaf, in order: a field of a struct after the one
    /// before it, an element of an array after the one before it.
    pub leaves: Vec<Datum>,
    /// True for a cell of static memory: the program writes it, and it is a
    /// place of its own whatever it holds.
    pub cell: bool,
}

/// The value of one leaf of a constant: what the linker or the compiler
/// knows before the program runs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Datum {
    /// A 64 bit word.
    I64(u64),
    /// An integer of another width, as its bits: nothing is set above the
    /// width.
    Int {
        /// The integer type.
        ty: Ty,
        /// The bits.
        bits: u64,
    },
    /// A vector, as the bits of each lane, lane 0 first: nothing is set
    /// above the width of a lane.
    Vector {
        /// The vector type.
        ty: VectorTy,
        /// The bits of each lane, one for each lane of `ty`.
        lanes: Vec<u64>,
    },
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
    /// The address of one field of the struct at an address of static
    /// memory: a symbol and a constant offset (`lang.md` 2.15 and 5).
    Field {
        /// The address of the struct: another constant, a declared value,
        /// or an address inside one.
        base: Box<Datum>,
        /// The struct it is a field of.
        of: LayoutId,
        /// The number of the field.
        field: u32,
    },
    /// The address of one element of the array at an address of static
    /// memory.
    Elem {
        /// The address of the first element.
        base: Box<Datum>,
        /// What one element holds.
        of: Lay,
        /// Which element.
        index: u64,
    },
    /// A value of a variant type: one constructor and the value of each of
    /// its leaves.
    Make {
        /// The variant type.
        variant: VariantId,
        /// The number of the constructor.
        ctor: u32,
        /// Its leaves, in order.
        fields: Vec<Datum>,
    },
}

/// A declared value whose type is an address: a data symbol the program
/// names and does not define. The linker gives its address, and the program
/// reads and writes what is there (`lang.md` 2.2 and 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The name the linker sees.
    pub name: String,
    /// What is at the address.
    pub lay: Lay,
}

/// A C function the program calls, with the C types it takes and gives back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Symbol {
    /// The name the linker sees.
    pub name: String,
    /// What it takes.
    pub params: Vec<CType>,
    /// True when it is written with `...` after `params`: a call passes
    /// more arguments after those, as C passes the arguments of `...`, each
    /// of the type of its operand (`lang.md` 5).
    pub variadic: bool,
    /// What it gives back, if anything.
    pub result: Option<CType>,
}

/// A function of the program that C calls: a `pub` definition of the root
/// module, under the name the linker sees (`lang.md` 5). C calls it with its
/// own convention and its own types, so the emitter writes an entry of that
/// name which takes them, calls the function and gives its result back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Export {
    /// The name the linker sees.
    pub name: String,
    /// The function it calls. It has no cycle, and it takes the leaves of
    /// `params` and gives back the leaves of `result`, in order, except
    /// what crosses through a block (`at` and `into`).
    pub func: FuncId,
    /// What C hands it.
    pub params: Vec<CType>,
    /// What C takes back, if anything.
    pub result: Option<CType>,
    /// One for each of `params`: true when the function takes the address
    /// of the block that holds the struct C handed over, one `ptr`, and
    /// reads the struct there. Nothing writes that block while the call
    /// runs.
    pub at: Vec<bool>,
    /// True when the function takes, after its arguments, the address of
    /// the block the result goes into, writes the result there and gives
    /// nothing back.
    pub into: bool,
}

/// A type that crosses the C boundary: one leaf, a signed integer, a `const`
/// pointer, a struct by value, or C's `int`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CType {
    /// One scalar or variant. An integer is an unsigned one, `uint8_t` to
    /// `uint64_t`, and a `byte` is an `unsigned char`.
    Leaf(Ty),
    /// A signed integer, `int8_t` to `int64_t`: a leaf of that width. The C
    /// ABI extends an integer narrower than a register by its sign, so the
    /// sign crosses with the type.
    Signed(Ty),
    /// A pointer C reads through and never writes, `const void *` or
    /// `const char *`: a parameter of a fixed C function the backend calls,
    /// the source of `memmove` and `memcpy` and the text of `puts`. A
    /// `Pointer(T)` in the prototype of an extern is `T *`, a `ptr` leaf
    /// (`lang.md` 5). It crosses as a `ptr` leaf.
    ConstPtr,
    /// A struct by value, built from its leaves in order.
    Struct(LayoutId),
    /// C's `int`: an `i64` argument is truncated to it, and a result of it is
    /// sign extended to `i64`.
    Int,
}

/// True for a C type that is one scalar: an integer, a byte, an address, or
/// a variant with no field. A struct and a variant with fields are not.
pub fn is_c_scalar(program: &Program, ctype: CType) -> bool {
    match ctype {
        CType::Leaf(Ty::Variant(variant)) => program
            .variant(variant)
            .is_some_and(|def| def.ctors.iter().all(|ctor| ctor.fields.is_empty())),
        CType::Leaf(Ty::Code) | CType::Struct(_) => false,
        CType::Leaf(_) | CType::Signed(_) | CType::ConstPtr | CType::Int => true,
    }
}

/// True for a C type C passes as it is among the arguments of `...`: an
/// integer of 32 or 64 bits, an address, or a `double`. C promotes a
/// narrower integer to `int` first and a `float` to `double`, and passes a
/// struct in a way of its own on each target (`lang.md` 5).
pub fn passes_unpromoted(ctype: CType) -> bool {
    matches!(
        ctype,
        CType::Leaf(Ty::I32 | Ty::I64 | Ty::Ptr | Ty::F64)
            | CType::Signed(Ty::I32 | Ty::I64)
            | CType::ConstPtr
            | CType::Int
    )
}

impl CType {
    /// The C type as it crosses: a `const` pointer is a `ptr` leaf, since
    /// `const` changes the prototype and not the bits.
    pub fn crossing(self) -> CType {
        match self {
            CType::ConstPtr => CType::Leaf(Ty::Ptr),
            other => other,
        }
    }
}

/// What a proof gave about a function and its parameters, and what the
/// attributes of its definition ask (`lang.md` 2.2). Everything is off until
/// a proof or an attribute turns it on.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct FunctionFacts {
    /// The function returns on every input.
    pub total: bool,
    /// One entry for each parameter of the entry block.
    pub params: Vec<ParamFacts>,
    /// What it gives back is one address, and never the null address.
    pub nonnull_result: bool,
    /// Whether its calls are inlined: `inline` or `noinline`. It comes from
    /// the source and not from a proof.
    pub inline: Inlining,
    /// `cold`: it is called rarely. It comes from the source and not from a
    /// proof.
    pub cold: bool,
}

/// Whether the calls of a function are inlined.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum Inlining {
    /// The optimizer decides.
    #[default]
    Default,
    /// Every call is inlined.
    Always,
    /// No call is.
    Never,
}

/// What a proof gave about one parameter.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ParamFacts {
    /// No other parameter points into what this one points at.
    pub noalias: bool,
    /// The function never writes through it.
    pub readonly: bool,
    /// It is never the null address.
    pub nonnull: bool,
    /// How many bytes from it may be read. Zero says nothing.
    pub dereferenceable: u64,
    /// It is an unsigned integer that is a power of two. The one fact that is
    /// not of an address.
    pub power_of_two: bool,
}

impl ParamFacts {
    /// True when it says anything of an address.
    pub fn of_address(&self) -> bool {
        self.noalias || self.readonly || self.nonnull || self.dereferenceable != 0
    }
}

/// One function: its blocks in order, the first of them the entry.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Function {
    /// What the function is called in the text form.
    pub name: String,
    /// The leaves it gives back.
    pub results: Vec<Ty>,
    /// Its blocks. `blocks[0]` is the entry and its parameters are the
    /// function's.
    pub blocks: Vec<Block>,
    /// The recursion cycle it belongs to. Functions of one cycle share a
    /// number and a calling convention.
    pub cycle: Option<u32>,
    /// What a proof gave about it.
    pub facts: FunctionFacts,
}

/// One block: its parameters, its instructions, and how it ends.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    /// The values the block takes, with their types. Block parameters are the
    /// only merge.
    pub params: Vec<(ValueId, Ty)>,
    /// What it does, in order.
    pub insts: Vec<Inst>,
    /// Where it goes.
    pub end: End,
}

/// One instruction: the values it defines and what it does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Inst {
    /// The values it defines, in order.
    pub results: Vec<ValueId>,
    /// What it does.
    pub op: Op,
}

/// What one instruction does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Op {
    /// A 64 bit constant.
    ConstI64(u64),
    /// A constant of an integer type, as its bits: nothing is set above the
    /// width.
    Const {
        /// The integer type.
        ty: Ty,
        /// The bits.
        bits: u64,
    },
    /// A vector constant: the bits of each lane, lane 0 first, nothing set
    /// above the width of a lane (`lang.md` 2.15).
    ConstVector {
        /// The vector type.
        ty: VectorTy,
        /// The bits of each lane, one for each lane of `ty`.
        lanes: Vec<u64>,
    },
    /// The null address.
    ConstNull,
    /// The address of a string constant.
    ConstString(StringId),
    /// The address of a function.
    ConstCode(FuncId),
    /// The address of a constant in read-only static data.
    ConstData(DataId),
    /// The address the linker gives a declared value.
    ConstDeclared(DeclaredId),
    /// The size in bytes of what a place in memory holds, on the target.
    SizeOf(Lay),
    /// Whether two addresses are one: constructor 0 when they are.
    Equal {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// Whether two addresses are not one: `Equal` the other way.
    Unequal {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// One operation on two integers of the type `ty`, which gives a third
    /// (`lang.md` 2.12).
    Int {
        /// What is computed.
        op: IntOp,
        /// The integer type of both operands and of the result.
        ty: Ty,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
    },
    /// One operation on one integer of the type `ty`, which gives a second.
    IntUnary {
        /// What is computed.
        op: UnaryOp,
        /// The integer type of the operand and of the result.
        ty: Ty,
        /// The operand.
        a: ValueId,
    },
    /// One operation on unsigned integers of the type `ty` that gives two:
    /// the low word and the high word of a result of twice the width.
    IntWide {
        /// What is computed.
        op: WideOp,
        /// The integer type of every operand and of both results.
        ty: Ty,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The carry or the borrow, of an operation that takes one.
        carry: Option<ValueId>,
    },
    /// One operation on two integers of the type `ty` that decides, when
    /// the program runs, what the operation owes: constructor 0 holds the
    /// result, constructor 1 holds nothing (`lang.md` 2.11).
    IntChecked {
        /// What is computed.
        op: CheckedOp,
        /// The operands are signed numbers.
        signed: bool,
        /// The integer type of both operands and of the result.
        ty: Ty,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        option: VariantId,
    },
    /// A comparison of two integers of the type `ty`: constructor 0 when it
    /// holds.
    IntCompare {
        /// What is asked.
        op: Compare,
        /// The integer type of both operands.
        ty: Ty,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// The bits of an integer at another width: cut from above when `to` is
    /// narrower, extended with zeroes or with the sign of the source when it
    /// is wider, and the same bits when it is as wide.
    Convert {
        /// The integer type of `a`.
        from: Ty,
        /// `a` is a signed number: a wider type takes its sign.
        signed: bool,
        /// The integer type of the result.
        to: Ty,
        /// The integer.
        a: ValueId,
    },
    /// The number an integer is, at another integer type, when that type
    /// has it: constructor 0 holds it, constructor 1 holds nothing.
    ConvertChecked {
        /// The integer type of `a`.
        from: Ty,
        /// `a` is a signed number.
        from_signed: bool,
        /// The integer type of the result.
        to: Ty,
        /// The result is a signed number.
        to_signed: bool,
        /// The integer.
        a: ValueId,
        /// The variant it gives back.
        option: VariantId,
    },
    /// The same bits at another type: a float and the integer of its width,
    /// either way. No instruction of the target: the bits stay.
    Bitcast {
        /// The type of `a`.
        from: Ty,
        /// The type of the result.
        to: Ty,
        /// The value.
        a: ValueId,
    },
    /// A change of the sign bit of a float of the type `ty`.
    FloatSign {
        /// What is done.
        op: SignOp,
        /// The float type of the operands and of the result.
        ty: Ty,
        /// The float whose bits below the sign are kept.
        a: ValueId,
        /// The float whose sign is taken, of `copy_sign`.
        b: Option<ValueId>,
    },
    /// An operation of arithmetic on floats of the type `ty`, as many as
    /// its `op` takes: `a`, then `b` and `c`.
    FloatArith {
        /// What is computed.
        op: FloatArith,
        /// The float type of the operands and of the result.
        ty: Ty,
        /// The first operand.
        a: ValueId,
        /// The second, of every operation but `sqrt`.
        b: Option<ValueId>,
        /// The third, of `fma`.
        c: Option<ValueId>,
    },
    /// A test of the bits of a float of the type `ty`: constructor 0 when it
    /// holds.
    FloatTest {
        /// What is asked.
        test: FloatTest,
        /// The float type of `a`.
        ty: Ty,
        /// The float.
        a: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// A comparison of two floats of the type `ty`: constructor 0 when it
    /// holds.
    FloatCompare {
        /// What is asked.
        op: FloatCompare,
        /// The float type of both operands.
        ty: Ty,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// A float as an integer: rounded towards zero, the nearest end of the
    /// range of the integer type where it is past it, and zero for a NaN.
    FloatToInt {
        /// The float type of `a`.
        from: Ty,
        /// The integer type of the result.
        to: Ty,
        /// The result is a signed number.
        signed: bool,
        /// The float.
        a: ValueId,
    },
    /// An integer as the float nearest it, a tie to the one whose last digit
    /// is even.
    IntToFloat {
        /// The integer type of `a`.
        from: Ty,
        /// `a` is a signed number.
        signed: bool,
        /// The float type of the result.
        to: Ty,
        /// The integer.
        a: ValueId,
    },
    /// A float at another precision: `fpext` to a wider one, which keeps
    /// the value, and `fptrunc` to a narrower one, which rounds it to the
    /// nearest. The two types differ.
    FloatConvert {
        /// The float type of `a`.
        from: Ty,
        /// The float type of the result.
        to: Ty,
        /// The float.
        a: ValueId,
    },
    /// A vector whose every lane is `a`, an integer of its lane type.
    Splat {
        /// The vector type of the result.
        ty: VectorTy,
        /// The integer.
        a: ValueId,
    },
    /// Lane `index` of a vector: an integer of its lane type. A proof says
    /// the index, an `i64` read unsigned, is below the count of lanes.
    Extract {
        /// The vector type of `v`.
        ty: VectorTy,
        /// The vector.
        v: ValueId,
        /// The lane.
        index: ValueId,
    },
    /// The vector `v` with lane `index` made `a`, and every other lane as it
    /// was. A proof says the index is below the count of lanes.
    Insert {
        /// The vector type of `v` and of the result.
        ty: VectorTy,
        /// The vector.
        v: ValueId,
        /// The lane, an `i64`.
        index: ValueId,
        /// The integer that lane becomes.
        a: ValueId,
    },
    /// One operation on each pair of lanes of two vectors of the type `ty`:
    /// what [`Op::Int`] computes of two integers, for an op that
    /// [`IntOp::on_vectors`]. A shift has a proof that the count of each
    /// lane is below the width.
    VectorInt {
        /// What is computed.
        op: IntOp,
        /// The vector type of both operands and of the result.
        ty: VectorTy,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
    },
    /// One operation on each lane of a vector of the type `ty`: what
    /// [`Op::IntUnary`] computes of one integer.
    VectorUnary {
        /// What is computed.
        op: UnaryOp,
        /// The vector type of the operand and of the result.
        ty: VectorTy,
        /// The operand.
        a: ValueId,
    },
    /// A comparison of each pair of lanes of two vectors of the type `ty`:
    /// a mask of that type, each lane all ones where it holds and zero where
    /// it does not.
    VectorCompare {
        /// What is asked.
        op: Compare,
        /// The vector type of both operands and of the mask.
        ty: VectorTy,
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
    },
    /// Each lane of `a` where the top bit of that lane of `mask` is set, and
    /// of `b` where it is clear.
    VectorSelect {
        /// The vector type of the mask, of both operands and of the result.
        ty: VectorTy,
        /// The mask.
        mask: ValueId,
        /// What a set lane picks.
        a: ValueId,
        /// What a clear lane picks.
        b: ValueId,
    },
    /// Lanes of two vectors of the type `ty` chosen by a constant mask:
    /// lane `i` of the result is lane `mask[i]` of `a` and `b` joined, `a`
    /// first. The result has the lane of `ty` and one lane for each index,
    /// and each index is below twice the count of `ty`.
    Shuffle {
        /// The vector type of both operands.
        ty: VectorTy,
        /// The vector type of the result.
        out: VectorTy,
        /// The first operand, lanes 0 to the count less one.
        a: ValueId,
        /// The second operand, the lanes after those of `a`.
        b: ValueId,
        /// The lane each lane of the result takes.
        mask: Vec<u32>,
    },
    /// The lanes of a vector of the type `ty` folded into one integer of
    /// its lane type.
    VectorReduce {
        /// What they are folded with.
        op: ReduceOp,
        /// The vector type of the operand.
        ty: VectorTy,
        /// The vector.
        a: ValueId,
    },
    /// Makes a variant value from the leaves of one constructor.
    Make {
        /// The variant type.
        variant: VariantId,
        /// The number of the constructor.
        ctor: u32,
        /// Its leaves, in order.
        fields: Vec<ValueId>,
    },
    /// The address of one field of a struct in memory.
    FieldAddr {
        /// The address of the struct.
        base: ValueId,
        /// The struct it is a field of.
        of: LayoutId,
        /// The number of the field.
        field: u32,
    },
    /// The address of one element of an array in memory.
    ElemAddr {
        /// The address of the first element.
        base: ValueId,
        /// What one element holds.
        of: Lay,
        /// Which element.
        index: ValueId,
        /// A proof says the element is inside the array.
        in_bounds: bool,
    },
    /// Reads one leaf from memory.
    Load {
        /// Where from.
        from: ValueId,
        /// What is read.
        ty: Ty,
        /// The read is one the machine does, every time and in order: the
        /// memory may change under the program.
        volatile: bool,
        /// The address may be any: nothing says the alignment of the leaf
        /// divides it (`lang.md` 2.10).
        unaligned: bool,
    },
    /// Writes one leaf to memory.
    Store {
        /// Where to.
        to: ValueId,
        /// What is written.
        value: ValueId,
        /// The write is one the machine does, every time and in order.
        volatile: bool,
        /// The address may be any: nothing says the alignment of the leaf
        /// divides it.
        unaligned: bool,
    },
    /// Reads the `i64` of an atomic cell, in one instruction (`lang.md` 4.10
    /// and 5).
    AtomicLoad {
        /// The address of the cell.
        from: ValueId,
        /// `relaxed`, `acquire`, `seqcst` or `seqcell`.
        order: Order,
    },
    /// Writes the `i64` of an atomic cell, in one instruction.
    AtomicStore {
        /// The address of the cell.
        to: ValueId,
        /// What is written, an `i64`.
        value: ValueId,
        /// `relaxed`, `release`, `seqcst` or `seqcell`.
        order: Order,
    },
    /// One compare and exchange on an atomic cell: `desired` is written
    /// whenever the cell holds `expected`. It gives the `i64` that was there,
    /// then whether it was the one expected: constructor 0 when it was.
    AtomicExchange {
        /// The address of the cell.
        at: ValueId,
        /// The value the cell is expected to hold, an `i64`.
        expected: ValueId,
        /// The value written when it does, an `i64`.
        desired: ValueId,
        /// The order when the value is the one expected.
        success: Order,
        /// The order of the read when it is not: `relaxed`, `acquire` or
        /// `seqcst`.
        failure: Order,
        /// The variant it gives back beside the value.
        dec: VariantId,
    },
    /// Updates the `i64` of an atomic cell in place, in one instruction, by
    /// `op` and `by`, and gives the value that was there. A sum and a
    /// difference wrap.
    AtomicRmw {
        /// The operation.
        op: Rmw,
        /// The address of the cell.
        at: ValueId,
        /// The operand, an `i64`.
        by: ValueId,
        /// Any order.
        order: Order,
    },
    /// A fence: `acquire`, `release`, `acqrel` or `seqcst`.
    Fence {
        /// The order.
        order: Order,
    },
    /// What a proof gave about a value, from here on: the facts of a
    /// parameter of a function put in place of its call, which hold of the
    /// argument (`lang.md` 5, the inline pass). Only the facts of a value
    /// are stated: `nonnull`, `deref` and `pow2`. `noalias` and `readonly`
    /// say what a call does, and the code put in place shows it.
    Assume {
        /// The value.
        value: ValueId,
        /// What holds of it.
        facts: ParamFacts,
    },
    /// The byte that is a number: an `i8` as a `byte`. It is nothing on the
    /// machine (`lang.md` 5).
    ByteOf {
        /// The number, an `i8`.
        number: ValueId,
    },
    /// The number of a byte, an `i8`: the number it is, or that byte of the
    /// number of the address it is a piece of. It exposes nothing.
    NumberOf {
        /// The byte.
        byte: ValueId,
    },
    /// A byte made a number that stays: one that nothing defined becomes
    /// some number, and any other is itself (`lang.md` 2.10).
    Freeze {
        /// The byte.
        byte: ValueId,
    },
    /// The number of an address, an `i64`. It exposes nothing: it is no way
    /// back to the address (`lang.md` 2.10).
    Address {
        /// The address.
        of: ValueId,
    },
    /// The address `by` bytes from `base`, in the allocation of `base`. The
    /// sum wraps, and nothing says the address is inside a cell.
    Offset {
        /// The address it starts from.
        base: ValueId,
        /// How many bytes further, an `i64`.
        by: ValueId,
    },
    /// The number of an address, exposed: a number may be turned back into
    /// this address from here on (`lang.md` 2.10).
    Expose {
        /// The address.
        of: ValueId,
    },
    /// The address a number is: one that an `Expose` gave, whose cell is
    /// still there. Two such cells have two numbers, so it is one address.
    /// Where there is none the program has no meaning (`lang.md` 2.10).
    FromExposed {
        /// The number, an `i64`.
        number: ValueId,
    },
    /// Makes a thread that runs `entry` on `arg`: `pthread_create` of C
    /// (`lang.md` 4.2 and 5). `entry` takes one address and gives nothing
    /// back. The handle of the thread, one word, is written at `handle`
    /// before the thread runs. It gives 0 when the thread was made, and
    /// another word when it was not: then nothing ran.
    ThreadCreate {
        /// Where the handle is written, an address.
        handle: ValueId,
        /// The function the thread runs.
        entry: FuncId,
        /// What it runs it on, an address.
        arg: ValueId,
    },
    /// Waits for a thread to end: `pthread_join` of C. A thread is joined
    /// once.
    ThreadJoin {
        /// The handle `ThreadCreate` wrote, an `i64`.
        thread: ValueId,
    },
    /// The address of a stack slot of the function, for a local with an
    /// address. The slot lives until the function returns, and one op always
    /// gives the same slot in one call. The address is a word: it may be
    /// returned, stored and handed to a tail call, and nothing loads or
    /// stores through it once the slot is gone (`lang.md` 2.10 and 5).
    Slot(Lay),
    /// The address of `count` elements of `of` on the stack, for an array whose
    /// length is known only at runtime. The stack is saved before the block
    /// that holds it and restored where control leaves the blocks that block
    /// dominates, so the cells end there. The address is a word: it may be
    /// returned, stored and handed to a tail call, and nothing loads or
    /// stores through it once the cells are gone (`lang.md` 4.2 and 5).
    Alloca {
        /// What one element holds.
        of: Lay,
        /// How many elements, an `i64`.
        count: ValueId,
    },
    /// Calls a function of the program.
    Call {
        /// Which function.
        func: FuncId,
        /// Its arguments, one for each leaf it takes.
        args: Vec<ValueId>,
    },
    /// Calls through a code address.
    CallCode {
        /// The code address.
        code: ValueId,
        /// What the callee takes.
        params: Vec<Ty>,
        /// What the callee gives back.
        results: Vec<Ty>,
        /// The arguments.
        args: Vec<ValueId>,
    },
    /// Calls a C function. A struct result gives the leaves of the struct.
    CallSymbol {
        /// Which symbol.
        symbol: SymbolId,
        /// The arguments, in the C types of the symbol.
        args: Vec<CArg>,
    },
    /// Calls a C function whose result is a struct or a variant with
    /// fields, and writes that result at an address, laid out as in any
    /// cell. It defines nothing. A result of more leaves than
    /// [`MOST_LEAVES`] comes back so, as does one that holds a value held in
    /// memory (`lang.md` 5).
    CallSymbolInto {
        /// Which symbol.
        symbol: SymbolId,
        /// The arguments, in the C types of the symbol.
        args: Vec<CArg>,
        /// Where the result is written.
        into: ValueId,
    },
}

/// One argument of a `CallSymbol`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CArg {
    /// One leaf.
    Leaf(ValueId),
    /// A struct, built from its leaves in order.
    Struct(LayoutId, Vec<ValueId>),
    /// A struct or a variant with fields, the C type of the parameter, as
    /// its bytes at this address. C gets a copy, and the block is only read.
    Block(ValueId),
}

/// How a block ends.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum End {
    /// Goes to another block of the same function.
    Jump {
        /// Where to.
        to: BlockId,
        /// What the block takes.
        args: Vec<ValueId>,
    },
    /// Takes a variant apart: each arm names a constructor and the block that
    /// takes its fields.
    Switch {
        /// The variant value.
        on: ValueId,
        /// The arms, by the number of the constructor. A constructor a proof
        /// ruled out has no arm.
        arms: Vec<(u32, BlockId)>,
    },
    /// Leaves the function with its results.
    Return(Vec<ValueId>),
    /// A call in tail position, inside one recursion cycle. It is a jump.
    TailCall {
        /// Which function.
        func: FuncId,
        /// Its arguments.
        args: Vec<ValueId>,
    },
    /// A proof says control never gets here.
    Unreachable,
}

impl End {
    /// The blocks this end goes to, in the order it names them. Every pass
    /// that walks the graph of blocks reads them here.
    pub fn targets(&self) -> impl Iterator<Item = BlockId> + '_ {
        let (one, arms) = match self {
            End::Jump { to, .. } => (Some(*to), &[][..]),
            End::Switch { arms, .. } => (None, arms.as_slice()),
            End::Return(_) | End::TailCall { .. } | End::Unreachable => (None, &[][..]),
        };
        one.into_iter().chain(arms.iter().map(|(_, to)| *to))
    }

    /// The blocks this end goes to, to be replaced.
    pub fn targets_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            End::Jump { to, .. } => vec![to],
            End::Switch { arms, .. } => arms.iter_mut().map(|(_, to)| to).collect(),
            End::Return(_) | End::TailCall { .. } | End::Unreachable => Vec::new(),
        }
    }
}

/// How many leaves one struct may list. A struct that crosses to C as its
/// leaves is that many values of the RIR, and an array field is its element
/// as many times as it has elements, so a bound keeps a large array from
/// becoming a list no machine holds. The verifier and the C ABI read this one
/// bound, so a struct the verifier lets cross as its leaves is never too
/// large for the emitter. A larger one crosses from a block and into one.
pub const MOST_LEAVES: u64 = 4096;

/// How deep one type may hold another by value: an array inside an array, a
/// variant inside a variant, a struct inside a struct. It is the one limit of
/// nesting of the lowering (`lang.md` section 8, LUS9002), which refuses a
/// type past it before anything is built, so the builder, the verifier and
/// the emitter, which hold the same bound, never refuse what it made.
pub const MOST_NESTING: usize = 256;

/// Why the leaves of a struct cannot be listed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LeavesError {
    /// The struct holds itself by value, straight or through another.
    Cycle(LayoutId),
    /// An id no struct has.
    Unknown(LayoutId),
    /// The struct holds more than [`MOST_LEAVES`] leaves.
    TooMany(LayoutId),
    /// An array of leaves holds more than [`MOST_LEAVES`] of them.
    TooManyInArray,
}

impl std::fmt::Display for LeavesError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LeavesError::Cycle(id) => {
                write!(out, "the layout {} holds itself by value", id.index())
            }
            LeavesError::Unknown(id) => write!(out, "no layout has the id {}", id.index()),
            LeavesError::TooMany(id) => write!(
                out,
                "the layout {} holds more than {MOST_LEAVES} leaves",
                id.index()
            ),
            LeavesError::TooManyInArray => {
                write!(out, "an array holds more than {MOST_LEAVES} leaves")
            }
        }
    }
}

/// One struct on the stack of the walk over the leaves.
struct Frame {
    id: LayoutId,
    /// The field to read next.
    next: usize,
    /// The leaves found so far.
    leaves: Vec<Ty>,
}

/// A whole program: everything the emitter reads.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Program {
    /// The variant types, by id.
    pub variants: Vec<VariantDef>,
    /// The struct layouts, by id. A `LayoutId` always names a struct; a leaf
    /// has no entry.
    pub layouts: Vec<StructDef>,
    /// The C functions, by id.
    pub symbols: Vec<Symbol>,
    /// The string constants as written, by id. The emitter adds the final 0.
    pub strings: Vec<Vec<u8>>,
    /// The constants in read-only static data, by id.
    pub data: Vec<DataDef>,
    /// The declared values, by id.
    pub declared: Vec<Declared>,
    /// The functions, by id.
    pub functions: Vec<Function>,
    /// The functions C calls, in the order they are written. Two of one
    /// function are one entry under two names: the second is an alias of
    /// the first.
    pub exports: Vec<Export>,
    /// Where the program starts. It takes nothing and returns nothing.
    pub main: Option<FuncId>,
}

impl Program {
    /// An empty program.
    pub fn new() -> Self {
        Program::default()
    }

    /// The variant of an id, or `None` when no variant has it.
    pub fn variant(&self, id: VariantId) -> Option<&VariantDef> {
        self.variants.get(id.index() as usize)
    }

    /// The struct of an id, or `None` when no struct has it.
    pub fn layout(&self, id: LayoutId) -> Option<&StructDef> {
        self.layouts.get(id.index() as usize)
    }

    /// The symbol of an id, or `None` when no symbol has it.
    pub fn symbol(&self, id: SymbolId) -> Option<&Symbol> {
        self.symbols.get(id.index() as usize)
    }

    /// The bytes of a string constant, or `None` when no string has that id.
    pub fn string(&self, id: StringId) -> Option<&[u8]> {
        self.strings.get(id.index() as usize).map(Vec::as_slice)
    }

    /// The constant of an id, or `None` when no constant has it.
    pub fn data(&self, id: DataId) -> Option<&DataDef> {
        self.data.get(id.index() as usize)
    }

    /// The declared value of an id, or `None` when none has it.
    pub fn declared(&self, id: DeclaredId) -> Option<&Declared> {
        self.declared.get(id.index() as usize)
    }

    /// The function of an id, or `None` when no function has it.
    pub fn function(&self, id: FuncId) -> Option<&Function> {
        self.functions.get(id.index() as usize)
    }

    /// How many leaves each struct holds, by the index of its id, however
    /// many they are. `None` is a struct that holds itself by value, holds a
    /// struct no layout has, or holds more leaves than 64 bits count.
    pub fn leaf_counts(&self) -> Vec<Option<u64>> {
        // Each struct is read once its fields are counted. The walk keeps
        // its own stack, so a struct that holds itself is `None` and never
        // a crash.
        let count = self.layouts.len();
        let mut counts: Vec<Option<Option<u64>>> = vec![None; count];
        let mut on_stack = vec![false; count];
        for start in 0..count {
            let mut stack = vec![start];
            while let Some(&node) = stack.last() {
                if counts.get(node).copied().flatten().is_some() {
                    stack.pop();
                    continue;
                }
                if let Some(mark) = on_stack.get_mut(node) {
                    *mark = true;
                }
                let fields = self.layouts.get(node).map_or(&[][..], |def| &def.fields);
                // A field whose struct is not counted yet is counted first.
                let waits = fields.iter().find_map(|field| match field.innermost().0 {
                    Lay::Struct(id) => {
                        let child = id.index() as usize;
                        let known = counts.get(child).copied().flatten().is_some();
                        let held = on_stack.get(child).copied().unwrap_or(true);
                        (!known && !held && child < count).then_some(child)
                    }
                    _ => None,
                });
                if let Some(child) = waits {
                    stack.push(child);
                    continue;
                }
                let mut total = Some(0u64);
                for field in fields {
                    let (inner, times) = field.innermost();
                    let one = match inner {
                        Lay::Leaf(_) | Lay::Bounded { .. } => Some(1),
                        // A struct still on the stack holds this one.
                        Lay::Struct(id) => {
                            counts.get(id.index() as usize).copied().flatten().flatten()
                        }
                        Lay::Array { .. } | Lay::Unaligned(_) => None,
                    };
                    let added = match (one, times) {
                        (Some(0), _) => Some(0),
                        (Some(one), Some(times)) => one.checked_mul(times),
                        _ => None,
                    };
                    total = match (total, added) {
                        (Some(total), Some(added)) => total.checked_add(added),
                        _ => None,
                    };
                }
                if let Some(slot) = counts.get_mut(node) {
                    *slot = Some(total);
                }
                if let Some(mark) = on_stack.get_mut(node) {
                    *mark = false;
                }
                stack.pop();
            }
        }
        counts.into_iter().map(Option::flatten).collect()
    }

    /// How many leaves a place in memory holds, with the count of each
    /// struct as [`Program::leaf_counts`] gives it.
    pub fn leaf_count(&self, counts: &[Option<u64>], lay: &Lay) -> Option<u64> {
        let (inner, times) = lay.innermost();
        let one = match inner {
            Lay::Leaf(_) | Lay::Bounded { .. } => 1,
            Lay::Struct(id) => counts.get(id.index() as usize).copied().flatten()?,
            Lay::Array { .. } | Lay::Unaligned(_) => return None,
        };
        if one == 0 {
            return Some(0);
        }
        one.checked_mul(times?)
    }

    /// Whether what a constructor holds in memory holds its fields: the
    /// leaves of its places in memory, in order, are its leaves. One with no
    /// place in memory holds each field as its one leaf.
    pub fn ctor_memory_fits(&self, counts: &[Option<u64>], ctor: &CtorDef) -> bool {
        let Some(lays) = &ctor.memory else {
            return true;
        };
        let mut leaves = Vec::with_capacity(ctor.fields.len());
        for lay in lays {
            let room = ctor
                .fields
                .len()
                .saturating_sub(leaves.len())
                .saturating_add(1);
            match self.first_leaves(counts, lay, room) {
                Some(found) => leaves.extend(found),
                None => return false,
            }
            if leaves.len() > ctor.fields.len() {
                return false;
            }
        }
        leaves == ctor.fields
    }

    /// The types of the first leaves a place in memory holds, in order, and
    /// no more than `most` of them. Unlike [`Program::lay_leaves`] it has no
    /// bound of its own: a constant table holds as many leaves as it has
    /// values. `None` when a struct of the place has no count.
    pub fn first_leaves(&self, counts: &[Option<u64>], lay: &Lay, most: usize) -> Option<Vec<Ty>> {
        /// What the walk still has to read.
        enum Work<'a> {
            One(&'a Lay),
            Many(&'a Lay, u64),
        }
        self.leaf_count(counts, lay)?;
        let mut out = Vec::new();
        let mut work = vec![Work::One(lay)];
        while let Some(top) = work.pop() {
            if out.len() >= most {
                break;
            }
            match top {
                Work::One(Lay::Leaf(ty) | Lay::Bounded { of: ty, .. }) => out.push(*ty),
                Work::One(Lay::Struct(id)) => {
                    // The place has a count, so no struct of it holds itself.
                    let def = self.layout(*id)?;
                    work.extend(def.fields.iter().rev().map(Work::One));
                }
                Work::One(Lay::Array { of, count }) => work.push(Work::Many(of, *count)),
                Work::One(Lay::Unaligned(of)) => work.push(Work::One(of)),
                // An element with no leaf is not walked, however many there
                // are.
                Work::Many(of, left) => {
                    if left > 0 && self.leaf_count(counts, of)? > 0 {
                        work.push(Work::Many(of, left - 1));
                        work.push(Work::One(of));
                    }
                }
            }
        }
        Some(out)
    }

    /// The leaves a struct holds, in order, however deep and however wide it
    /// is. An array field gives the leaves of its element once for each
    /// element. A struct that holds itself by value gives
    /// `LeavesError::Cycle`, and one of more than [`MOST_LEAVES`] leaves gives
    /// `LeavesError::TooMany`.
    pub fn layout_leaves(&self, id: LayoutId) -> Result<Vec<Ty>, LeavesError> {
        // The walk keeps its own stack and remembers what each struct came out
        // as, so a struct that shares its parts is read once for each part and
        // one that holds itself is an error, never a crash. A field whose
        // struct is not known yet is read again once that struct is done.
        let count = self.layouts.len();
        let mut memo: Vec<Option<Vec<Ty>>> = vec![None; count];
        let mut on_stack = vec![false; count];
        let mut stack: Vec<Frame> = Vec::new();
        self.push_frame(id, &mut stack, &mut on_stack)?;
        while let Some(top) = stack.last() {
            let current = top.id;
            let index = top.next;
            let def = self.layout(current).ok_or(LeavesError::Unknown(current))?;
            let Some(field) = def.fields.get(index) else {
                let Some(done) = stack.pop() else {
                    break;
                };
                if let Some(slot) = on_stack.get_mut(done.id.index() as usize) {
                    *slot = false;
                }
                match memo.get_mut(done.id.index() as usize) {
                    Some(slot) => *slot = Some(done.leaves),
                    None => return Err(LeavesError::Unknown(done.id)),
                }
                continue;
            };
            let (inner, times) = field.innermost();
            let one: Vec<Ty> = match inner {
                Lay::Struct(child) => match memo.get(child.index() as usize).cloned().flatten() {
                    Some(leaves) => leaves,
                    None => {
                        self.push_frame(*child, &mut stack, &mut on_stack)?;
                        continue;
                    }
                },
                Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => vec![*ty],
                // `innermost` never stops at an array.
                Lay::Array { .. } | Lay::Unaligned(_) => {
                    return Err(LeavesError::Unknown(current));
                }
            };
            // An element with no leaf adds nothing however many times it is
            // repeated, and a count near 2^64 must not be walked.
            if one.is_empty() {
                if let Some(top) = stack.last_mut() {
                    top.next = index + 1;
                }
                continue;
            }
            let times = times.ok_or(LeavesError::TooMany(id))?;
            let added = (one.len() as u64)
                .checked_mul(times)
                .ok_or(LeavesError::TooMany(id))?;
            if let Some(top) = stack.last_mut() {
                let total = (top.leaves.len() as u64)
                    .checked_add(added)
                    .ok_or(LeavesError::TooMany(id))?;
                if total > MOST_LEAVES {
                    return Err(LeavesError::TooMany(id));
                }
                top.next = index + 1;
                for _ in 0..times {
                    top.leaves.extend_from_slice(&one);
                }
            }
        }
        match memo.get(id.index() as usize).cloned().flatten() {
            Some(leaves) => Ok(leaves),
            None => Err(LeavesError::Unknown(id)),
        }
    }

    /// Puts one struct on the walk's stack. A struct that is on the stack
    /// already holds itself.
    fn push_frame(
        &self,
        id: LayoutId,
        stack: &mut Vec<Frame>,
        on_stack: &mut [bool],
    ) -> Result<(), LeavesError> {
        let index = id.index() as usize;
        if self.layout(id).is_none() {
            return Err(LeavesError::Unknown(id));
        }
        match on_stack.get_mut(index) {
            Some(slot) if *slot => return Err(LeavesError::Cycle(id)),
            Some(slot) => *slot = true,
            None => return Err(LeavesError::Unknown(id)),
        }
        stack.push(Frame {
            id,
            next: 0,
            leaves: Vec::new(),
        });
        Ok(())
    }

    /// The leaves a place in memory holds, in order. An array gives the leaves
    /// of its element once for each element, and a list longer than
    /// [`MOST_LEAVES`] is `LeavesError::TooMany`, named by the struct inside
    /// when there is one.
    pub fn lay_leaves(&self, lay: &Lay) -> Result<Vec<Ty>, LeavesError> {
        let (inner, times) = lay.innermost();
        let one = match inner {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => vec![*ty],
            Lay::Struct(id) => self.layout_leaves(*id)?,
            Lay::Array { .. } | Lay::Unaligned(_) => Vec::new(),
        };
        // An element with no leaf gives none, and its count is not walked.
        if one.is_empty() {
            return Ok(Vec::new());
        }
        let too_many = || match inner {
            Lay::Struct(id) => LeavesError::TooMany(*id),
            _ => LeavesError::TooManyInArray,
        };
        let times = times.ok_or_else(too_many)?;
        let total = (one.len() as u64).checked_mul(times).ok_or_else(too_many)?;
        if total > MOST_LEAVES {
            return Err(too_many());
        }
        let mut leaves = Vec::with_capacity(usize::try_from(total).unwrap_or(0));
        for _ in 0..times {
            leaves.extend_from_slice(&one);
        }
        Ok(leaves)
    }

    /// The leaves a C type holds, in order. C's `int` is one `i64`: the
    /// emitter sign extends it.
    pub fn ctype_leaves(&self, ctype: CType) -> Option<Vec<Ty>> {
        match ctype {
            CType::Leaf(ty) | CType::Signed(ty) => Some(vec![ty]),
            CType::ConstPtr => Some(vec![Ty::Ptr]),
            CType::Int => Some(vec![Ty::I64]),
            CType::Struct(id) => self.layout_leaves(id).ok(),
        }
    }

    /// The types of the values an instruction defines. An id it names that no
    /// definition has gives `None`.
    pub fn op_result_types(&self, op: &Op) -> Option<Vec<Ty>> {
        let one = |ty: Ty| Some(vec![ty]);
        match op {
            Op::ConstI64(_) | Op::SizeOf(_) => one(Ty::I64),
            Op::Const { ty, .. } | Op::Int { ty, .. } | Op::IntUnary { ty, .. } => one(*ty),
            Op::IntWide { ty, .. } => Some(vec![*ty, *ty]),
            Op::Convert { to, .. } => one(*to),
            Op::IntChecked { option, .. } | Op::ConvertChecked { option, .. } => {
                one(Ty::Variant(*option))
            }
            Op::IntCompare { dec, .. } => one(Ty::Variant(*dec)),
            Op::Bitcast { to, .. }
            | Op::FloatToInt { to, .. }
            | Op::IntToFloat { to, .. }
            | Op::FloatConvert { to, .. } => one(*to),
            Op::FloatSign { ty, .. } | Op::FloatArith { ty, .. } => one(*ty),
            Op::ConstVector { ty, .. }
            | Op::Splat { ty, .. }
            | Op::Insert { ty, .. }
            | Op::VectorInt { ty, .. }
            | Op::VectorUnary { ty, .. }
            | Op::VectorCompare { ty, .. }
            | Op::VectorSelect { ty, .. } => one(Ty::Vector(*ty)),
            Op::Shuffle { out, .. } => one(Ty::Vector(*out)),
            Op::Extract { ty, .. } | Op::VectorReduce { ty, .. } => one(ty.lane()),
            Op::FloatTest { dec, .. } | Op::FloatCompare { dec, .. } => one(Ty::Variant(*dec)),
            Op::ConstNull | Op::ConstString(_) | Op::ConstData(_) | Op::ConstDeclared(_) => {
                one(Ty::Ptr)
            }
            Op::ConstCode(_) => one(Ty::Code),
            Op::Equal { dec, .. } | Op::Unequal { dec, .. } => one(Ty::Variant(*dec)),
            Op::Make { variant, .. } => one(Ty::Variant(*variant)),
            Op::FieldAddr { .. } | Op::ElemAddr { .. } | Op::Slot(_) | Op::Alloca { .. } => {
                one(Ty::Ptr)
            }
            Op::Load { ty, .. } => one(*ty),
            Op::Store { .. } => Some(Vec::new()),
            Op::AtomicLoad { .. } | Op::AtomicRmw { .. } => one(Ty::I64),
            Op::Address { .. } | Op::Expose { .. } => one(Ty::I64),
            Op::NumberOf { .. } => one(Ty::I8),
            Op::ByteOf { .. } | Op::Freeze { .. } => one(Ty::Byte),
            Op::Offset { .. } | Op::FromExposed { .. } => one(Ty::Ptr),
            Op::AtomicStore { .. }
            | Op::Fence { .. }
            | Op::Assume { .. }
            | Op::ThreadJoin { .. } => Some(Vec::new()),
            Op::ThreadCreate { entry, .. } => self.function(*entry).and(one(Ty::I64)),
            Op::AtomicExchange { dec, .. } => Some(vec![Ty::I64, Ty::Variant(*dec)]),
            Op::Call { func, .. } => self.function(*func).map(|func| func.results.clone()),
            Op::CallCode { results, .. } => Some(results.clone()),
            Op::CallSymbol { symbol, .. } => match self.symbol(*symbol)?.result {
                None => Some(Vec::new()),
                Some(ctype) => self.ctype_leaves(ctype),
            },
            Op::CallSymbolInto { symbol, .. } => self.symbol(*symbol).map(|_| Vec::new()),
        }
    }

    /// How many values an instruction defines, or `None` when an id it names
    /// has no definition.
    pub fn op_result_count(&self, op: &Op) -> Option<usize> {
        self.op_result_types(op).map(|types| types.len())
    }

    /// The type of every value a function defines, by the number of the value.
    /// A value whose instruction names an unknown id is left out.
    pub fn value_types(&self, func: &Function) -> BTreeMap<u32, Ty> {
        let mut types = BTreeMap::new();
        for block in &func.blocks {
            for &(value, ty) in &block.params {
                types.insert(value.index(), ty);
            }
            for inst in &block.insts {
                let Some(results) = self.op_result_types(&inst.op) else {
                    continue;
                };
                for (value, ty) in inst.results.iter().zip(results) {
                    types.insert(value.index(), ty);
                }
            }
        }
        types
    }
}

impl VariantDef {
    /// The constructor that holds the one address, when the variant is a
    /// niche: two constructors, one of which holds exactly one `ptr` and the
    /// other nothing. Such a variant is that one word, and the null address is
    /// the empty constructor, because an address the program holds is never
    /// null. A variant with no tag, or with a tag its definition fixes, is
    /// no niche, whatever its shape.
    pub fn niche(&self) -> Option<u32> {
        if self.untagged || self.tagged.is_some() {
            return None;
        }
        let [first, second] = self.ctors.as_slice() else {
            return None;
        };
        match (first.fields.as_slice(), second.fields.as_slice()) {
            ([Ty::Ptr], []) => Some(0),
            ([], [Ty::Ptr]) => Some(1),
            _ => None,
        }
    }

    /// The constructor of a number, or `None` when the variant has no such
    /// constructor.
    pub fn ctor(&self, number: u32) -> Option<&CtorDef> {
        self.ctors.get(number as usize)
    }

    /// The number of the constructor of a name, or `None` when the variant has
    /// none.
    pub fn ctor_number(&self, name: &str) -> Option<u32> {
        let found = self.ctors.iter().position(|ctor| ctor.name == name)?;
        u32::try_from(found).ok()
    }
}

impl Function {
    /// The block of an id, or `None` when the function has no such block.
    pub fn block(&self, id: BlockId) -> Option<&Block> {
        self.blocks.get(id.index() as usize)
    }

    /// The entry block, or `None` when the function has no block at all.
    pub fn entry(&self) -> Option<&Block> {
        self.blocks.first()
    }

    /// The parameters of the function: those of its entry block.
    pub fn params(&self) -> &[(ValueId, Ty)] {
        match self.blocks.first() {
            Some(block) => &block.params,
            None => &[],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_id_is_four_bytes_and_an_option_of_one_too() {
        assert_eq!(size_of::<FuncId>(), 4);
        assert_eq!(size_of::<Option<FuncId>>(), 4);
    }

    /// A program with `Node = struct { i64, ptr }` and `Pair = struct { i64,
    /// Node }`, so that the leaves of `Pair` come from two levels.
    fn nested() -> Program {
        let mut program = Program::new();
        program.layouts = vec![
            StructDef {
                name: "Node".to_string(),
                fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)],
            },
            StructDef {
                name: "Pair".to_string(),
                fields: vec![Lay::Leaf(Ty::I64), Lay::Struct(LayoutId::new(0))],
            },
        ];
        program
    }

    #[test]
    fn the_leaves_of_a_layout_come_out_in_order() {
        let program = nested();
        assert_eq!(
            program.layout_leaves(LayoutId::new(1)),
            Ok(vec![Ty::I64, Ty::I64, Ty::Ptr])
        );
        assert_eq!(
            program.layout_leaves(LayoutId::new(0)),
            Ok(vec![Ty::I64, Ty::Ptr])
        );
        assert_eq!(program.lay_leaves(&Lay::Leaf(Ty::Code)), Ok(vec![Ty::Code]));
    }

    #[test]
    fn a_layout_that_holds_itself_is_an_error() {
        let mut program = Program::new();
        program.layouts = vec![StructDef {
            name: "Loop".to_string(),
            fields: vec![Lay::Struct(LayoutId::new(0))],
        }];
        assert_eq!(
            program.layout_leaves(LayoutId::new(0)),
            Err(LeavesError::Cycle(LayoutId::new(0)))
        );
    }

    #[test]
    fn a_layout_that_holds_itself_through_another_is_an_error() {
        let mut program = Program::new();
        program.layouts = vec![
            StructDef {
                name: "A".to_string(),
                fields: vec![Lay::Struct(LayoutId::new(1))],
            },
            StructDef {
                name: "B".to_string(),
                fields: vec![Lay::Struct(LayoutId::new(0))],
            },
        ];
        assert_eq!(
            program.layout_leaves(LayoutId::new(0)),
            Err(LeavesError::Cycle(LayoutId::new(0)))
        );
    }

    #[test]
    fn an_unknown_layout_is_an_error() {
        let program = Program::new();
        assert_eq!(
            program.layout_leaves(LayoutId::new(2)),
            Err(LeavesError::Unknown(LayoutId::new(2)))
        );
    }

    #[test]
    fn a_layout_that_doubles_at_every_level_has_all_its_leaves() {
        // Thirteen levels of `struct { A, A }` are 8192 leaves. The walk reads
        // each level once because it remembers what it came out as.
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "L0".to_string(),
            fields: vec![Lay::Leaf(Ty::I64)],
        });
        for level in 1..13u32 {
            let below = Lay::Struct(LayoutId::new(level - 1));
            program.layouts.push(StructDef {
                name: format!("L{level}"),
                fields: vec![below.clone(), below],
            });
        }
        let leaves = program
            .layout_leaves(LayoutId::new(12))
            .expect("nothing holds itself");
        assert_eq!(leaves.len(), 1 << 12);
        assert!(leaves.iter().all(|ty| *ty == Ty::I64));
    }

    #[test]
    fn an_empty_struct_has_no_leaf() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Unit".to_string(),
            fields: Vec::new(),
        });
        assert_eq!(program.layout_leaves(LayoutId::new(0)), Ok(Vec::new()));
    }

    #[test]
    fn the_results_of_an_op_follow_from_the_op() {
        let program = Program::new();
        assert_eq!(
            program.op_result_types(&Op::ConstI64(3)),
            Some(vec![Ty::I64])
        );
        assert_eq!(program.op_result_types(&Op::ConstNull), Some(vec![Ty::Ptr]));
        assert_eq!(
            program.op_result_types(&Op::Store {
                to: ValueId::new(0),
                value: ValueId::new(1),
                volatile: false,
                unaligned: false,
            }),
            Some(Vec::new())
        );
        assert_eq!(
            program.op_result_types(&Op::Load {
                from: ValueId::new(0),
                ty: Ty::Code,
                volatile: false,
                unaligned: false,
            }),
            Some(vec![Ty::Code])
        );
    }

    #[test]
    fn the_results_of_a_call_come_from_the_callee() {
        let mut program = Program::new();
        program.functions.push(Function {
            name: "two".to_string(),
            results: vec![Ty::I64, Ty::Ptr],
            blocks: Vec::new(),
            cycle: None,
            facts: FunctionFacts::default(),
        });
        let call = Op::Call {
            func: FuncId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_count(&call), Some(2));
        let missing = Op::Call {
            func: FuncId::new(1),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_count(&missing), None);
    }

    #[test]
    fn a_symbol_with_a_struct_result_gives_its_leaves() {
        let mut program = nested();
        program.symbols.push(Symbol {
            name: "make_node".to_string(),
            params: Vec::new(),
            variadic: false,
            result: Some(CType::Struct(LayoutId::new(0))),
        });
        let call = Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_types(&call), Some(vec![Ty::I64, Ty::Ptr]));
    }

    #[test]
    fn a_symbol_that_gives_back_a_c_int_gives_one_word() {
        let mut program = Program::new();
        program.symbols.push(Symbol {
            name: "puts".to_string(),
            params: vec![CType::Leaf(Ty::Ptr)],
            variadic: false,
            result: Some(CType::Int),
        });
        let call = Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_types(&call), Some(vec![Ty::I64]));
    }

    #[test]
    fn a_symbol_whose_struct_holds_itself_gives_no_results() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Loop".to_string(),
            fields: vec![Lay::Struct(LayoutId::new(0))],
        });
        program.symbols.push(Symbol {
            name: "bad".to_string(),
            params: Vec::new(),
            variadic: false,
            result: Some(CType::Struct(LayoutId::new(0))),
        });
        let call = Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_types(&call), None);
    }

    #[test]
    fn an_array_gives_the_leaves_of_its_element_once_for_each_element() {
        let mut program = nested();
        program.layouts.push(StructDef {
            name: "Grid".to_string(),
            fields: vec![
                Lay::array(Lay::Struct(LayoutId::new(0)), 2),
                Lay::array(Lay::array(Lay::Leaf(Ty::Code), 1), 2),
                Lay::array(Lay::Leaf(Ty::I64), 0),
            ],
        });
        assert_eq!(
            program.layout_leaves(LayoutId::new(2)),
            Ok(vec![Ty::I64, Ty::Ptr, Ty::I64, Ty::Ptr, Ty::Code, Ty::Code])
        );
        assert_eq!(
            program.lay_leaves(&Lay::array(Lay::Struct(LayoutId::new(1)), 2)),
            Ok(vec![Ty::I64, Ty::I64, Ty::Ptr, Ty::I64, Ty::I64, Ty::Ptr])
        );
    }

    #[test]
    fn an_array_of_empty_structs_of_any_count_has_no_leaf_and_is_not_walked() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "E".to_string(),
            fields: Vec::new(),
        });
        let many = Lay::array(Lay::Struct(LayoutId::new(0)), u64::MAX);
        program.layouts.push(StructDef {
            name: "H".to_string(),
            fields: vec![many.clone()],
        });
        // Nested, the count does not even fit in 64 bits.
        program.layouts.push(StructDef {
            name: "N".to_string(),
            fields: vec![Lay::array(many.clone(), u64::MAX)],
        });
        assert_eq!(program.layout_leaves(LayoutId::new(1)), Ok(Vec::new()));
        assert_eq!(program.layout_leaves(LayoutId::new(2)), Ok(Vec::new()));
        assert_eq!(program.lay_leaves(&many), Ok(Vec::new()));
        assert_eq!(
            program.lay_leaves(&Lay::array(many, u64::MAX)),
            Ok(Vec::new())
        );
    }

    #[test]
    fn an_array_of_too_many_leaves_is_an_error_and_is_not_built() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Huge".to_string(),
            fields: vec![Lay::array(Lay::Leaf(Ty::I64), u64::MAX)],
        });
        assert_eq!(
            program.layout_leaves(LayoutId::new(0)),
            Err(LeavesError::TooMany(LayoutId::new(0)))
        );
        assert_eq!(
            program.lay_leaves(&Lay::array(Lay::Leaf(Ty::I64), MOST_LEAVES + 1)),
            Err(LeavesError::TooManyInArray)
        );
        assert!(
            program
                .lay_leaves(&Lay::array(Lay::Leaf(Ty::I64), MOST_LEAVES))
                .is_ok()
        );
    }

    #[test]
    fn a_niche_is_one_address_beside_nothing() {
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let def = |ctors| VariantDef {
            name: "V".to_string(),
            ctors,
            untagged: false,
            tagged: None,
        };
        let niche = |ctors: Vec<CtorDef>| def(ctors).niche();
        assert_eq!(
            niche(vec![ctor("a", vec![Ty::Ptr]), ctor("b", vec![])]),
            Some(0)
        );
        assert_eq!(
            niche(vec![ctor("a", vec![]), ctor("b", vec![Ty::Ptr])]),
            Some(1)
        );
        assert_eq!(
            niche(vec![ctor("a", vec![Ty::Code]), ctor("b", vec![])]),
            None
        );
        assert_eq!(
            niche(vec![ctor("a", vec![Ty::Ptr]), ctor("b", vec![Ty::Ptr])]),
            None
        );
        assert_eq!(
            niche(vec![ctor("a", vec![Ty::Ptr, Ty::I64]), ctor("b", vec![])]),
            None
        );
        assert_eq!(
            niche(vec![
                ctor("a", vec![Ty::Ptr]),
                ctor("b", vec![]),
                ctor("c", vec![])
            ]),
            None
        );
    }
}
