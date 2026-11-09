//! The class a field is held at inside a value held at a class (`lang.md`
//! 2.4). The uses of each binder are counted and checked by the kernel
//! (`docs/compiler.md` 3.5); what the checker keeps of the count is this
//! table, which the passes that infer read.

use lus_term::ids::Class;

/// The table of `lang.md` 2.4: the class a field of class `field` is held at
/// in a value held at `holder`. A value in the program holds each field at
/// the field's own class, a value held `tracked` holds nothing in the
/// program, so a `free` field of it is only mentioned and a `linear` field is held
/// `tracked` in its turn, and every field of an erased value is erased.
/// Building a value follows the same table, every cell of it: a field of
/// class `linear` in a value held at `free` is held at `linear`, as the kernel holds it.
///
/// # Cost
///
/// Constant: one `match` on the two classes.
///
/// # Mirrors
///
/// `lus_kernel::class::held` checks this again: the class a field is held at
/// inside a value of a given class (`lang.md` 2.4).
///
/// # Called by
///
/// [`crate::check::typing::held_at`], `crate::check::action`.
pub fn held_in(holder: Class, field: Class) -> Class {
    match (holder, field) {
        (Class::Zero, _) | (_, Class::Zero) => Class::Zero,
        (Class::One | Class::Many, field) => field,
        (Class::Tracked, Class::Many) => Class::Zero,
        (Class::Tracked, Class::One | Class::Tracked) => Class::Tracked,
    }
}
