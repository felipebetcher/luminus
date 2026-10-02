//! The LLVM intrinsics the emitter calls and the declarations they need, and
//! the two functions of C a thread is made and joined with.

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
    /// `llvm.stacksave.p0`: the stack pointer before a block that makes an
    /// array on the stack.
    StackSave,
    /// `llvm.stackrestore.p0`: the stack pointer again, where control leaves
    /// the blocks that array lives in.
    StackRestore,
    /// `pthread_create` of C: a thread is made (`lang.md` 5).
    ThreadCreate,
    /// `pthread_join` of C: a thread is waited for.
    ThreadJoin,
}

impl Intrinsic {
    /// Its name in LLVM.
    pub fn name(self) -> &'static str {
        match self {
            Intrinsic::Trap => "llvm.trap",
            Intrinsic::AddOverflow => "llvm.uadd.with.overflow.i64",
            Intrinsic::MulOverflow => "llvm.umul.with.overflow.i64",
            Intrinsic::StackSave => "llvm.stacksave.p0",
            Intrinsic::StackRestore => "llvm.stackrestore.p0",
            Intrinsic::ThreadCreate => "pthread_create",
            Intrinsic::ThreadJoin => "pthread_join",
        }
    }

    /// The line that declares it.
    pub fn declaration(self) -> &'static str {
        match self {
            Intrinsic::Trap => "declare void @llvm.trap()",
            Intrinsic::AddOverflow => "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)",
            Intrinsic::MulOverflow => "declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64)",
            Intrinsic::StackSave => "declare ptr @llvm.stacksave.p0()",
            Intrinsic::StackRestore => "declare void @llvm.stackrestore.p0(ptr)",
            // `pthread_t` is one word on every target: an address on Apple's,
            // an integer on Linux. Both cross as an `i64` does.
            Intrinsic::ThreadCreate => "declare i32 @pthread_create(ptr, ptr, ptr, ptr)",
            Intrinsic::ThreadJoin => "declare i32 @pthread_join(i64, ptr)",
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
    pub fn c_names(&self) -> impl Iterator<Item = &'static str> {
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

/// Writes the overflow intrinsic of a checked add or multiply and binds its two
/// halves. `operands` are the two `i64` the op is on, and `into` the names the
/// sum and the bit that says it wrapped are bound to: they are the slot and the
/// tag of the option the op gives back, so there is no branch.
pub fn checked_overflow(
    out: &mut String,
    names: &mut Names,
    used: &mut Used,
    which: Checked,
    operands: (&str, &str),
    into: (&str, &str),
) {
    let (a, b) = operands;
    let (sum, wrapped) = into;
    let pair = names.take();
    used.add(which.intrinsic());
    let _ = writeln!(
        out,
        "  {pair} = call {{ i64, i1 }} @{}(i64 {a}, i64 {b})",
        which.intrinsic().name()
    );
    let _ = writeln!(out, "  {sum} = extractvalue {{ i64, i1 }} {pair}, 0");
    let _ = writeln!(out, "  {wrapped} = extractvalue {{ i64, i1 }} {pair}, 1");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_module_declares_each_intrinsic_once_and_in_one_order() {
        let mut used = Used::default();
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
        let mut used = Used::default();
        checked_overflow(
            &mut out,
            &mut names,
            &mut used,
            Checked::Add,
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
            Checked::Mul,
            ("7", "%v1"),
            ("%v2.1", "%v2.0"),
        );
        assert!(out.contains("@llvm.umul.with.overflow.i64(i64 7, i64 %v1)"));
        assert_eq!(Checked::Mul.intrinsic(), Intrinsic::MulOverflow);
    }
}
