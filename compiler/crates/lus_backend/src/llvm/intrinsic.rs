//! The LLVM intrinsics the emitter calls and the declarations they need, and
//! the two functions of C a thread is made and joined with.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::llvm::text::Names;
use crate::rir::ReduceOp;

/// One LLVM intrinsic. The order is the order the declarations come out in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Intrinsic {
    /// `llvm.trap`: the program stops where a proof said control never goes.
    Trap,
    /// `llvm.uadd.with.overflow.i64` and its like: the result of an add, a
    /// subtract or a multiply and whether it fits, of unsigned or of signed
    /// numbers, at one of the four widths.
    Overflow(Checked, Sign, Width),
    /// `llvm.ctpop.i64` and its like: an intrinsic of one integer type that
    /// gives one of that type, at one of the four widths.
    Integer(OnBits, Width),
    /// `llvm.ctpop.v4i32` and its like: the same intrinsic on each lane of
    /// a vector of that many lanes of the width.
    Lanes(OnBits, Width, u32),
    /// `llvm.vector.reduce.add.v4i32` and its like: the lanes of a vector
    /// of that many lanes of the width folded into one integer.
    Reduce(ReduceOp, Width, u32),
    /// `llvm.fabs.f64` and `llvm.copy_sign.f64`, and the same of `f32`: a
    /// float with its sign bit cleared, or with that of a second float.
    Sign(FloatSign, Precision),
    /// `llvm.is.fpclass.f64` and of `f32`: whether a float is of the
    /// classes its mask names.
    IsFpclass(Precision),
    /// `llvm.sqrt.f64` and `llvm.fma.f64`, and the same of `f32`: the root
    /// of a float, and a product and a sum rounded once.
    Arith(FloatRounded, Precision),
    /// `llvm.fptosi.sat.i64.f64` and its like: a float as an integer of the
    /// sign and the width, saturated.
    FpToIntSat(Sign, Width, Precision),
    /// `llvm.assume`: a condition a proof says holds.
    Assume,
    /// `llvm.stacksave.p0`: the stack pointer before a block that makes an
    /// array on the stack.
    StackSave,
    /// `llvm.stackrestore.p0`: the stack pointer again, where control leaves
    /// the blocks that array lives in.
    StackRestore,
    /// `llvm.memcpy.p0.p0.i64`: the bytes of a struct that crosses to C
    /// through memory, copied between a block of the program and the block
    /// the call hands over or takes back.
    Memcpy,
    /// `pthread_create` of C: a thread is made (`lang.md` 5).
    ThreadCreate,
    /// `pthread_join` of C: a thread is waited for.
    ThreadJoin,
}

/// Whether the numbers of an overflow intrinsic are unsigned or signed. The
/// unsigned one comes first, so the declarations of a module that has both
/// come out in that order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Sign {
    /// `u`.
    Unsigned,
    /// `s`.
    Signed,
}

/// The width of the numbers of an overflow intrinsic.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Width {
    /// `i8`.
    W8,
    /// `i16`.
    W16,
    /// `i32`.
    W32,
    /// `i64`.
    W64,
}

impl Width {
    /// The width of that many bits, if it is one of the four.
    pub fn of_bits(bits: u32) -> Option<Width> {
        match bits {
            8 => Some(Width::W8),
            16 => Some(Width::W16),
            32 => Some(Width::W32),
            64 => Some(Width::W64),
            _ => None,
        }
    }

    /// The LLVM type of an integer of this width.
    pub fn text(self) -> &'static str {
        match self {
            Width::W8 => "i8",
            Width::W16 => "i16",
            Width::W32 => "i32",
            Width::W64 => "i64",
        }
    }
}

/// The precision of the float of an intrinsic.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Precision {
    /// `float`.
    Single,
    /// `double`.
    Double,
}

impl Precision {
    /// How the name of an intrinsic writes it.
    pub fn suffix(self) -> &'static str {
        match self {
            Precision::Single => "f32",
            Precision::Double => "f64",
        }
    }

    /// The LLVM type of a float of this precision.
    pub fn text(self) -> &'static str {
        match self {
            Precision::Single => "float",
            Precision::Double => "double",
        }
    }
}

/// An intrinsic of arithmetic on floats, rounded as its instruction is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FloatRounded {
    /// `llvm.sqrt`.
    Sqrt,
    /// `llvm.fma`.
    Fma,
}

/// An intrinsic on the sign bit of a float.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FloatSign {
    /// `llvm.fabs`.
    Fabs,
    /// `llvm.copy_sign`.
    Copysign,
}

impl Intrinsic {
    /// Its name in LLVM.
    pub fn name(self) -> String {
        match self {
            Intrinsic::Trap => "llvm.trap".to_string(),
            Intrinsic::Overflow(which, sign, width) => {
                let sign = match sign {
                    Sign::Unsigned => "u",
                    Sign::Signed => "s",
                };
                format!("llvm.{sign}{}.with.overflow.{}", which.text(), width.text())
            }
            Intrinsic::Integer(which, width) => format!("llvm.{}.{}", which.text(), width.text()),
            Intrinsic::Lanes(which, width, count) => {
                format!("llvm.{}.v{count}{}", which.text(), width.text())
            }
            Intrinsic::Reduce(op, width, count) => {
                format!("llvm.vector.reduce.{}.v{count}{}", op.text(), width.text())
            }
            Intrinsic::Sign(which, precision) => {
                let which = match which {
                    FloatSign::Fabs => "fabs",
                    FloatSign::Copysign => "copysign",
                };
                format!("llvm.{which}.{}", precision.suffix())
            }
            Intrinsic::IsFpclass(precision) => format!("llvm.is.fpclass.{}", precision.suffix()),
            Intrinsic::Arith(which, precision) => {
                let which = match which {
                    FloatRounded::Sqrt => "sqrt",
                    FloatRounded::Fma => "fma",
                };
                format!("llvm.{which}.{}", precision.suffix())
            }
            Intrinsic::FpToIntSat(sign, width, precision) => {
                let sign = match sign {
                    Sign::Unsigned => "u",
                    Sign::Signed => "s",
                };
                format!(
                    "llvm.fpto{sign}i.sat.{}.{}",
                    width.text(),
                    precision.suffix()
                )
            }
            Intrinsic::Assume => "llvm.assume".to_string(),
            Intrinsic::StackSave => "llvm.stacksave.p0".to_string(),
            Intrinsic::StackRestore => "llvm.stackrestore.p0".to_string(),
            Intrinsic::Memcpy => "llvm.memcpy.p0.p0.i64".to_string(),
            Intrinsic::ThreadCreate => "pthread_create".to_string(),
            Intrinsic::ThreadJoin => "pthread_join".to_string(),
        }
    }

    /// The line that declares it.
    pub fn declaration(self) -> String {
        match self {
            Intrinsic::Trap => "declare void @llvm.trap()".to_string(),
            Intrinsic::Overflow(_, _, width) => {
                let kind = width.text();
                format!("declare {{ {kind}, i1 }} @{}({kind}, {kind})", self.name())
            }
            Intrinsic::Integer(which, width) => {
                let kind = width.text();
                let mut params = vec![kind; which.operands()];
                if which.asks_zero() {
                    params.push("i1");
                }
                format!("declare {kind} @{}({})", self.name(), params.join(", "))
            }
            Intrinsic::Lanes(which, width, count) => {
                let kind = format!("<{count} x {}>", width.text());
                let mut params = vec![kind.as_str(); which.operands()];
                if which.asks_zero() {
                    params.push("i1");
                }
                format!("declare {kind} @{}({})", self.name(), params.join(", "))
            }
            Intrinsic::Reduce(_, width, count) => format!(
                "declare {} @{}(<{count} x {}>)",
                width.text(),
                self.name(),
                width.text()
            ),
            Intrinsic::Sign(which, precision) => {
                let kind = precision.text();
                let params = match which {
                    FloatSign::Fabs => kind.to_string(),
                    FloatSign::Copysign => format!("{kind}, {kind}"),
                };
                format!("declare {kind} @{}({params})", self.name())
            }
            Intrinsic::Arith(which, precision) => {
                let kind = precision.text();
                let params = match which {
                    FloatRounded::Sqrt => kind.to_string(),
                    FloatRounded::Fma => format!("{kind}, {kind}, {kind}"),
                };
                format!("declare {kind} @{}({params})", self.name())
            }
            Intrinsic::IsFpclass(precision) => {
                format!(
                    "declare i1 @{}({}, i32 immarg)",
                    self.name(),
                    precision.text()
                )
            }
            Intrinsic::FpToIntSat(_, width, precision) => {
                format!(
                    "declare {} @{}({})",
                    width.text(),
                    self.name(),
                    precision.text()
                )
            }
            Intrinsic::Assume => "declare void @llvm.assume(i1 noundef)".to_string(),
            Intrinsic::StackSave => "declare ptr @llvm.stacksave.p0()".to_string(),
            Intrinsic::StackRestore => "declare void @llvm.stackrestore.p0(ptr)".to_string(),
            Intrinsic::Memcpy => {
                "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)".to_string()
            }
            // `pthread_t` is one word on every target: an address on Apple's,
            // an integer on Linux. Both cross as an `i64` does.
            Intrinsic::ThreadCreate => {
                "declare i32 @pthread_create(ptr, ptr, ptr, ptr)".to_string()
            }
            Intrinsic::ThreadJoin => "declare i32 @pthread_join(i64, ptr)".to_string(),
        }
    }
}

/// The intrinsics one module calls. Each is declared once, and the set is
/// sorted, so the text never depends on the order the functions were written.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Used {
    used: BTreeSet<Intrinsic>,
}

impl Used {
    /// Says that the module calls this intrinsic.
    pub fn add(&mut self, which: Intrinsic) {
        self.used.insert(which);
    }

    /// True when the module calls this one.
    pub fn has(&self, which: Intrinsic) -> bool {
        self.used.contains(&which)
    }

    /// The names of the functions of C among them: a symbol of the program
    /// may not have one of these names.
    pub fn c_names(&self) -> impl Iterator<Item = String> {
        self.used
            .iter()
            .map(|which| which.name())
            .filter(|name| !name.starts_with("llvm."))
    }

    /// One declaration a line, in the order of [`Intrinsic`]. It is empty when
    /// the module calls none.
    pub fn declarations(&self) -> String {
        let mut out = String::new();
        for which in &self.used {
            let _ = writeln!(out, "{}", which.declaration());
        }
        out
    }
}

/// Which checked op an overflow intrinsic is for.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Checked {
    /// A checked add.
    Add,
    /// A checked subtract.
    Sub,
    /// A checked multiply.
    Mul,
}

impl Checked {
    /// How the name of its intrinsic writes it.
    pub fn text(self) -> &'static str {
        match self {
            Checked::Add => "add",
            Checked::Sub => "sub",
            Checked::Mul => "mul",
        }
    }
}

/// An intrinsic of one integer type that gives one of that type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum OnBits {
    /// How many bits are ones.
    Ctpop,
    /// How many zeros stand above the highest one.
    Ctlz,
    /// How many zeros stand below the lowest one.
    Cttz,
    /// The bytes in the other order. LLVM has it of a width of whole pairs
    /// of bytes only.
    Bswap,
    /// The bits in the other order.
    Bitreverse,
    /// The lesser of two unsigned numbers.
    Umin,
    /// The lesser of two signed numbers.
    Smin,
    /// The greater of two unsigned numbers.
    Umax,
    /// The greater of two signed numbers.
    Smax,
    /// The high word of two words shifted left, modulo the width: a
    /// rotation left where both words are one.
    Fshl,
    /// The low word of two words shifted right, modulo the width.
    Fshr,
}

impl OnBits {
    /// How the name of its intrinsic writes it.
    pub fn text(self) -> &'static str {
        match self {
            OnBits::Ctpop => "ctpop",
            OnBits::Ctlz => "ctlz",
            OnBits::Cttz => "cttz",
            OnBits::Bswap => "bswap",
            OnBits::Bitreverse => "bitreverse",
            OnBits::Umin => "umin",
            OnBits::Smin => "smin",
            OnBits::Umax => "umax",
            OnBits::Smax => "smax",
            OnBits::Fshl => "fshl",
            OnBits::Fshr => "fshr",
        }
    }

    /// How many integers it takes.
    pub fn operands(self) -> usize {
        match self {
            OnBits::Ctpop | OnBits::Ctlz | OnBits::Cttz | OnBits::Bswap | OnBits::Bitreverse => 1,
            OnBits::Umin | OnBits::Smin | OnBits::Umax | OnBits::Smax => 2,
            OnBits::Fshl | OnBits::Fshr => 3,
        }
    }

    /// True for the two counts of zeros, which take a bit after their
    /// operand: whether a zero operand gives poison.
    pub fn asks_zero(self) -> bool {
        matches!(self, OnBits::Ctlz | OnBits::Cttz)
    }
}

/// Writes an intrinsic of one integer type and binds what it gives to
/// `into`. A count of zeros is asked with `false`: at zero it is the width,
/// as `count_leading_zeros` and `count_trailing_zeros` of `fixed_integers.lus` are.
pub fn on_bits(
    out: &mut String,
    used: &mut Used,
    (which, width): (OnBits, Width),
    operands: &[&str],
    into: &str,
) {
    let kind = width.text();
    let mut args: Vec<String> = operands
        .iter()
        .map(|operand| format!("{kind} {operand}"))
        .collect();
    if which.asks_zero() {
        args.push("i1 false".to_string());
    }
    let intrinsic = Intrinsic::Integer(which, width);
    used.add(intrinsic);
    let _ = writeln!(
        out,
        "  {into} = call {kind} @{}({})",
        intrinsic.name(),
        args.join(", ")
    );
}

/// Writes an intrinsic of one integer type on each lane of a vector of
/// `count` lanes and binds the vector it gives to `into`. A count of zeros
/// is asked with `false`, as [`on_bits`] asks it.
pub fn on_lanes(
    out: &mut String,
    used: &mut Used,
    (which, width, count): (OnBits, Width, u32),
    operands: &[&str],
    into: &str,
) {
    let kind = format!("<{count} x {}>", width.text());
    let mut args: Vec<String> = operands
        .iter()
        .map(|operand| format!("{kind} {operand}"))
        .collect();
    if which.asks_zero() {
        args.push("i1 false".to_string());
    }
    let intrinsic = Intrinsic::Lanes(which, width, count);
    used.add(intrinsic);
    let _ = writeln!(
        out,
        "  {into} = call {kind} @{}({})",
        intrinsic.name(),
        args.join(", ")
    );
}

/// Writes an overflow intrinsic and binds its two halves. `operands` are
/// the two integers the op is on, and `into` the names the result and the
/// bit that says it does not fit are bound to: they are the slot and the tag
/// of the option the op gives back, so there is no branch.
pub fn checked_overflow(
    out: &mut String,
    names: &mut Names,
    used: &mut Used,
    which: Intrinsic,
    operands: (&str, &str),
    into: (&str, &str),
) {
    let Intrinsic::Overflow(_, _, width) = which else {
        return;
    };
    let kind = width.text();
    let (a, b) = operands;
    let (sum, wrapped) = into;
    let pair = names.take();
    used.add(which);
    let _ = writeln!(
        out,
        "  {pair} = call {{ {kind}, i1 }} @{}({kind} {a}, {kind} {b})",
        which.name()
    );
    let _ = writeln!(out, "  {sum} = extractvalue {{ {kind}, i1 }} {pair}, 0");
    let _ = writeln!(out, "  {wrapped} = extractvalue {{ {kind}, i1 }} {pair}, 1");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_module_declares_each_intrinsic_once_and_in_one_order() {
        let mut used = Used::default();
        assert_eq!(used.declarations(), "");
        used.add(Intrinsic::Overflow(
            Checked::Mul,
            Sign::Unsigned,
            Width::W64,
        ));
        used.add(Intrinsic::Trap);
        used.add(Intrinsic::Overflow(
            Checked::Mul,
            Sign::Unsigned,
            Width::W64,
        ));
        assert_eq!(
            used.declarations(),
            "declare void @llvm.trap()\n\
             declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)\n"
        );
    }

    #[test]
    fn a_checked_add_calls_the_intrinsic_and_takes_the_pair_apart() {
        let mut out = String::new();
        let mut names = Names::new();
        let mut used = Used::default();
        checked_overflow(
            &mut out,
            &mut names,
            &mut used,
            Intrinsic::Overflow(Checked::Add, Sign::Unsigned, Width::W64),
            ("%v0", "%v1"),
            ("%v2.1", "%v2.0"),
        );
        assert_eq!(
            out,
            "  %t.0 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %v0, i64 %v1)\n\
             \x20 %v2.1 = extractvalue { i64, i1 } %t.0, 0\n\
             \x20 %v2.0 = extractvalue { i64, i1 } %t.0, 1\n"
        );
        assert_eq!(
            used.declarations(),
            "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)\n"
        );
    }

    #[test]
    fn a_checked_multiply_calls_the_other_intrinsic() {
        let mut out = String::new();
        let mut names = Names::new();
        let mut used = Used::default();
        checked_overflow(
            &mut out,
            &mut names,
            &mut used,
            Intrinsic::Overflow(Checked::Mul, Sign::Unsigned, Width::W64),
            ("7", "%v1"),
            ("%v2.1", "%v2.0"),
        );
        assert!(out.contains("@llvm.umul.with.overflow.i64(i64 7, i64 %v1)"));
    }

    #[test]
    fn an_intrinsic_on_lanes_names_its_vector_type() {
        let count = Intrinsic::Lanes(OnBits::Ctlz, Width::W16, 8);
        assert_eq!(count.name(), "llvm.ctlz.v8i16");
        assert_eq!(
            count.declaration(),
            "declare <8 x i16> @llvm.ctlz.v8i16(<8 x i16>, i1)"
        );
        let fold = Intrinsic::Reduce(ReduceOp::MinSigned, Width::W8, 64);
        assert_eq!(fold.name(), "llvm.vector.reduce.smin.v64i8");
        assert_eq!(
            fold.declaration(),
            "declare i8 @llvm.vector.reduce.smin.v64i8(<64 x i8>)"
        );
    }

    #[test]
    fn an_overflow_intrinsic_has_its_sign_and_its_width_in_its_name() {
        let signed = Intrinsic::Overflow(Checked::Sub, Sign::Signed, Width::W16);
        assert_eq!(signed.name(), "llvm.ssub.with.overflow.i16");
        assert_eq!(
            signed.declaration(),
            "declare { i16, i1 } @llvm.ssub.with.overflow.i16(i16, i16)"
        );
        let mut used = Used::default();
        used.add(signed);
        used.add(Intrinsic::Overflow(Checked::Add, Sign::Unsigned, Width::W8));
        assert_eq!(
            used.declarations(),
            "declare { i8, i1 } @llvm.uadd.with.overflow.i8(i8, i8)\n\
             declare { i16, i1 } @llvm.ssub.with.overflow.i16(i16, i16)\n"
        );
        assert_eq!(used.c_names().count(), 0);
    }
}
