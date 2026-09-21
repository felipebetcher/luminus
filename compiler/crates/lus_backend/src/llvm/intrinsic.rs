//! The LLVM intrinsics the emitter calls and the declarations they need
//! (M5.B5).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::llvm::text::Names;

/// One LLVM intrinsic. The order is the order the declarations come out in.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Intrinsic {
    /// `llvm.trap`: the program stops where a proof said control never goes.
    Trap,
    /// `llvm.uadd.with.overflow.i64`: the sum and whether it wrapped.
    AddOverflow,
    /// `llvm.umul.with.overflow.i64`: the product and whether it wrapped.
    MulOverflow,
}

impl Intrinsic {
    /// Its name in LLVM.
    pub fn name(self) -> &'static str {
        match self {
            Intrinsic::Trap => "llvm.trap",
            Intrinsic::AddOverflow => "llvm.uadd.with.overflow.i64",
            Intrinsic::MulOverflow => "llvm.umul.with.overflow.i64",
        }
    }

    /// The line that declares it.
    pub fn declaration(self) -> &'static str {
        match self {
            Intrinsic::Trap => "declare void @llvm.trap()",
            Intrinsic::AddOverflow => "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)",
            Intrinsic::MulOverflow => "declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)",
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
    /// Nothing yet.
    pub fn new() -> Used {
        Used::default()
    }

    /// Says that the module calls this intrinsic.
    pub fn add(&mut self, which: Intrinsic) {
        self.used.insert(which);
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Checked {
    /// `add checked`.
    Add,
    /// `mul checked`.
    Mul,
}

impl Checked {
    /// The intrinsic it calls.
    pub fn intrinsic(self) -> Intrinsic {
        match self {
            Checked::Add => Intrinsic::AddOverflow,
            Checked::Mul => Intrinsic::MulOverflow,
        }
    }
}

/// What a checked op gives: the answer, wrapped, and the bit that says it
/// wrapped.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Overflow {
    /// The name of the `i64` the op comes out as when it does not wrap.
    pub sum: String,
    /// The name of the `i1` that is 1 when it wrapped.
    pub wrapped: String,
}

/// Writes the overflow intrinsic of a checked add or multiply and gives the
/// names of its two halves. `a` and `b` are `i64` operands. The variant these
/// two make is M5.B7, which calls this and builds it.
pub fn checked_overflow(
    out: &mut String,
    names: &mut Names,
    used: &mut Used,
    which: Checked,
    a: &str,
    b: &str,
) -> Overflow {
    let pair = names.take();
    let sum = names.take();
    let wrapped = names.take();
    used.add(which.intrinsic());
    let _ = writeln!(
        out,
        "  {pair} = call {{ i64, i1 }} @{}(i64 {a}, i64 {b})",
        which.intrinsic().name()
    );
    let _ = writeln!(out, "  {sum} = extractvalue {{ i64, i1 }} {pair}, 0");
    let _ = writeln!(out, "  {wrapped} = extractvalue {{ i64, i1 }} {pair}, 1");
    Overflow { sum, wrapped }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_module_declares_each_intrinsic_once_and_in_one_order() {
        let mut used = Used::new();
        assert_eq!(used.declarations(), "");
        used.add(Intrinsic::MulOverflow);
        used.add(Intrinsic::Trap);
        used.add(Intrinsic::MulOverflow);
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
        let mut used = Used::new();
        let found = checked_overflow(&mut out, &mut names, &mut used, Checked::Add, "%v0", "%v1");
        assert_eq!(found.sum, "%t.1");
        assert_eq!(found.wrapped, "%t.2");
        assert_eq!(
            out,
            "  %t.0 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %v0, i64 %v1)\n\
             \x20 %t.1 = extractvalue { i64, i1 } %t.0, 0\n\
             \x20 %t.2 = extractvalue { i64, i1 } %t.0, 1\n"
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
        let mut used = Used::new();
        checked_overflow(&mut out, &mut names, &mut used, Checked::Mul, "7", "%v1");
        assert!(out.contains("@llvm.umul.with.overflow.i64(i64 7, i64 %v1)"));
        assert_eq!(Checked::Mul.intrinsic(), Intrinsic::MulOverflow);
    }
}
