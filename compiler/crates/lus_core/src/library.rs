//! The names of `std/` the compiler knows, in one table: the file under the
//! root `std`, the name, and what the name is (`lang.md` 2.9 and 2.11).
//!
//! The elaborator finds each name as the library declares it and says so to
//! the signature by its [`Known`] id. Every other pass reads the id, through
//! [`Builtins`](crate::signature::Builtins), and never the name: a file of a
//! program named like a file of the library is not the library, since it is
//! not under the root `std`.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::ids::{CtorId, GlobalId, TypeConId};

/// What a name of the table is in the library.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// A definition or a declaration: a global.
    Global,
    /// An inductive type.
    Type,
    /// A constructor of the type of the table it names.
    Ctor(Known),
}

/// What the library declared for a name of the table.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Found {
    /// The global of a definition or a declaration.
    Global(GlobalId),
    /// An inductive type former.
    Type(TypeConId),
    /// A constructor.
    Ctor(CtorId),
}

/// The table. Each line is the id, the file under the root `std`, the name
/// and its kind, after what the checker reads the name for.
macro_rules! table {
    ($(
        $(#[$what:meta])*
        $known:ident: $module:literal $name:literal $kind:ident $(($of:ident))?;
    )*) => {
        /// A name of `std/` the compiler knows.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub enum Known {
            $(
                #[doc = concat!("`", $name, "` of `", $module, ".lus`.")]
                $(#[$what])*
                $known,
            )*
        }

        impl Known {
            /// Every name of the table, in the order of the table.
            pub const ALL: &'static [Known] = &[$(Known::$known),*];

            /// The file that declares it, as a path under the root `std`.
            pub fn module(self) -> &'static str {
                match self {
                    $(Known::$known => $module,)*
                }
            }

            /// The name as the file writes it. A constructor's name is its
            /// own, without the type's.
            pub fn name(self) -> &'static str {
                match self {
                    $(Known::$known => $name,)*
                }
            }

            /// What the name is.
            pub fn kind(self) -> Kind {
                match self {
                    $(Known::$known => Kind::$kind $((Known::$of))?,)*
                }
            }
        }
    };
}

table! {
    // `prelude.lus`
    ///
    /// `Objective` of the prelude, which says that a type does not depend
    /// on what a thread has seen (`lang.md` 3.8).
    PreludeObjective: "prelude" "Objective" Global;
    ///
    /// `Capturable` of the prelude, which says that a type is objective
    /// held at `ghost`, as what a lambda captures is (`lang.md` 2.5, 3.8).
    PreludeCapturable: "prelude" "Capturable" Global;
    ///
    /// `NoMask` of the prelude, which says that a type mentions no `Mask`
    /// or `Opened` (`lang.md` 4.8).
    PreludeNoMask: "prelude" "NoMask" Global;
    ///
    /// `depth` of the prelude, the largest bound of a `Mask` a type reaches
    /// (`lang.md` 3.6).
    PreludeDepth: "prelude" "depth" Global;
    ///
    /// `Nat` of the prelude.
    PreludeNat: "prelude" "Nat" Type;
    ///
    /// `array_len` of the prelude, the length of the content of an array.
    PreludeArrayLen: "prelude" "array_len" Global;
    ///
    /// `add` of the prelude.
    PreludeAdd: "prelude" "add" Global;
    ///
    /// `truncated_difference` of the prelude, which truncates at zero.
    PreludeSub: "prelude" "truncated_difference" Global;
    ///
    /// `half` of the prelude.
    PreludeHalf: "prelude" "half" Global;
    ///
    /// `power_of_two` of the prelude, which a closed width makes a closed number
    /// (`lang.md` 2.11).
    PreludePow2: "prelude" "power_of_two" Global;
    ///
    /// `mul`, `nat_total_quotient` and `nat_total_remainder` of the prelude, which compute in binary on
    /// closed numbers as `add` does (`lang.md` 2.11).
    PreludeMul: "prelude" "mul" Global;
    ///
    /// `nat_total_quotient` of the prelude: the quotient rounded down, and zero by zero.
    PreludeDiv: "prelude" "nat_total_quotient" Global;
    ///
    /// `nat_total_remainder` of the prelude: the remainder, and the dividend by zero.
    PreludeRem: "prelude" "nat_total_remainder" Global;
    ///
    /// `bitwise` of the prelude, the operation its `Bitwise` names on the
    /// low bits of two numbers (`lang.md` 2.11).
    PreludeBitwise: "prelude" "bitwise" Global;
    ///
    /// `int_difference` of the prelude, the difference of two `Nat` as an `Int`:
    /// the one function of `Int` that counts, which every other is written
    /// with (`lang.md` 2.11).
    PreludeIntDiff: "prelude" "int_difference" Global;
    ///
    /// `Le` of the prelude, a `type`.
    PreludeLe: "prelude" "Le" Type;
    ///
    /// `Lt` of the prelude, a function that gives `Le(succ(m), n)`.
    PreludeLt: "prelude" "Lt" Global;
    ///
    /// `exact_sub` of the prelude, what `a - b` stands for where a `Nat` is
    /// expected: `truncated_difference` with the proof that `b <= a` (`lang.md` 2.12).
    PreludeExactSub: "prelude" "exact_sub" Global;
    ///
    /// `exact_div` and `exact_rem` of the prelude, what `a / b` and `a % b`
    /// stand for where a `Nat` is expected: `nat_total_quotient` and `nat_total_remainder` with the proof
    /// that `b` is not zero.
    PreludeExactDiv: "prelude" "exact_div" Global;
    PreludeExactRem: "prelude" "exact_rem" Global;
    ///
    /// `Equal` of the prelude, a `type`.
    PreludeEq: "prelude" "Equal" Type;
    ///
    /// Its one constructor.
    PreludeEqCtorRefl: "prelude" "Refl" Ctor(PreludeEq);
    ///
    /// `symmetry` of the prelude, which reads an equality the other way round.
    PreludeSym: "prelude" "symmetry" Global;
    ///
    /// `transitivity` of the prelude, which joins two equalities.
    PreludeTrans: "prelude" "transitivity" Global;
    ///
    /// `congruence` of the prelude, which applies a function to both sides
    /// (`lang.md` 3.2).
    PreludeCong: "prelude" "congruence" Global;
    ///
    /// `cast` of the prelude, which transports a value along an equality
    /// (`lang.md` 3.4).
    PreludeCast: "prelude" "cast" Global;
    ///
    /// `congruence_with` of the prelude: `congruence` over a function that takes what
    /// it would capture as its first binder (`lang.md` 2.5).
    PreludeCongWith: "prelude" "congruence_with" Global;
    ///
    /// `cast_with` of the prelude: `cast` under a family that takes what it
    /// would capture as its first binder (`lang.md` 2.5).
    PreludeCastWith: "prelude" "cast_with" Global;
    ///
    /// `Not` of the prelude, a function that gives a function type.
    PreludeNot: "prelude" "Not" Global;
    ///
    /// `Empty` of the prelude, the one goal form with no atom: what a hole of
    /// it decides is that the hypotheses contradict each other (`lang.md`
    /// 3.1).
    PreludeEmpty: "prelude" "Empty" Type;
    ///
    /// `Lex` of the prelude, a `type`.
    PreludeLex: "prelude" "Lex" Type;
    ///
    /// `NoSize` of the prelude, a declared type former.
    PreludeNoSize: "prelude" "NoSize" Global;
    ///
    /// `Filled` of the prelude, a declared type former: every cell of every
    /// array in a value is full (`lang.md` 3.1).
    PreludeFilled: "prelude" "Filled" Global;
    ///
    /// `Accessible` of the prelude, the type of a fuel (`lang.md` 2.8).
    PreludeAcc: "prelude" "Accessible" Type;
    ///
    /// `nat_well_founded` of the prelude, the first fuel of one measure.
    PreludeWfNat: "prelude" "nat_well_founded" Global;
    ///
    /// `Int` of the prelude, the integers of specification (`lang.md` 2.11).
    PreludeInt: "prelude" "Int" Type;
    ///
    /// `int_negation` of the prelude.
    PreludeIntNeg: "prelude" "int_negation" Global;
    ///
    /// `int_add` of the prelude.
    PreludeIntAdd: "prelude" "int_add" Global;
    ///
    /// `int_sub` of the prelude, which is not truncated.
    PreludeIntSub: "prelude" "int_sub" Global;
    ///
    /// `int_mul` of the prelude.
    PreludeIntMul: "prelude" "int_mul" Global;
    ///
    /// `int_total_quotient` of the prelude, the quotient rounded towards zero.
    PreludeIntDiv: "prelude" "int_total_quotient" Global;
    ///
    /// `int_total_remainder` of the prelude, the remainder that goes with `int_total_quotient`.
    PreludeIntRem: "prelude" "int_total_remainder" Global;
    ///
    /// `int_exact_div` and `int_exact_rem` of the prelude, what `a / b` and
    /// `a % b` stand for where an `Int` is expected.
    PreludeIntExactDiv: "prelude" "int_exact_div" Global;
    PreludeIntExactRem: "prelude" "int_exact_rem" Global;
    ///
    /// `floored_quotient` of the prelude, the quotient by a `Nat` rounded down.
    PreludeIntFloor: "prelude" "floored_quotient" Global;
    ///
    /// `modulo` of the prelude, the remainder that goes with `floored_quotient`,
    /// a `Nat`.
    PreludeIntMod: "prelude" "modulo" Global;
    ///
    /// `IntLe` of the prelude, the order of `Int`.
    PreludeIntLe: "prelude" "IntLe" Global;
    ///
    /// `IntLt` of the prelude, the strict order of `Int`.
    PreludeIntLt: "prelude" "IntLt" Global;
    ///
    /// `Unit` of the prelude, the type of what gives no value.
    PreludeUnit: "prelude" "Unit" Type;
    PreludeOption: "prelude" "Option" Type;
    PreludeResult: "prelude" "Result" Type;
    ///
    /// `Full` of the prelude, which says that a content is full: a goal form
    /// (`lang.md` 3.1).
    PreludeFull: "prelude" "Full" Type;
    ///
    /// `Splits` of the prelude, a declared type former: every token a content
    /// of the type holds has a part (`lang.md` 3.7).
    PreludeSplits: "prelude" "Splits" Global;
    ///
    /// `Array` of the prelude, the `extern` former of the type of `n` values of
    /// a `T` (`lang.md` 2.10).
    PreludeArray: "prelude" "Array" Global;
    ///
    /// `Content` of the prelude, what one cell holds.
    PreludeContent: "prelude" "Content" Type;
    ///
    /// `contents` of the prelude, which reads a list of values as a list of
    /// full contents.
    PreludeContents: "prelude" "contents" Global;
    ///
    /// `List` of the prelude, what `[a, b]` is in an erased position.
    PreludeList: "prelude" "List" Type;
    ///
    /// `content_at` of the prelude, which reads one cell of the content of an
    /// array.
    PreludeContentAt: "prelude" "content_at" Global;
    ///
    /// `update` of the prelude, which writes one cell of the content of an
    /// array.
    PreludeUpdate: "prelude" "update" Global;
    ///
    /// `take` of the prelude, the content of the left piece of a `split`.
    PreludeTake: "prelude" "take" Global;
    ///
    /// `drop` of the prelude, the content of the right piece of a `split`.
    PreludeDrop: "prelude" "drop" Global;
    ///
    /// `append` of the prelude, the content of what `join` gives.
    PreludeAppend: "prelude" "append" Global;
    ///
    /// `replicate` of the prelude, what `[e; n]` is.
    PreludeReplicate: "prelude" "replicate" Global;
    ///
    /// `set_nth` of the prelude.
    PreludeSetNth: "prelude" "set_nth" Global;
    ///
    /// `length` of the prelude, the length of a content.
    PreludeLength: "prelude" "length" Global;
    ///
    /// `eq_nat` of the prelude, the decision a split on an index of a content
    /// is a `match` on (`lang.md` 3.1).
    PreludeEqNat: "prelude" "eq_nat" Global;
    ///
    /// `content_at_update_same` of the prelude, a step of the contents
    /// (`lang.md` 3.1).
    PreludeContentAtUpdateSame: "prelude" "content_at_update_same" Global;
    ///
    /// `update_update` of the prelude: two updates of one cell are the
    /// second, which is the content a write at an index over a content of
    /// class `free` leaves (`lang.md` 2.10).
    PreludeUpdateUpdate: "prelude" "update_update" Global;
    ///
    /// `content_at_update_other` of the prelude, a step of the contents.
    PreludeContentAtUpdateOther: "prelude" "content_at_update_other" Global;
    ///
    /// `content_at_append_left` of the prelude, a step of the contents.
    PreludeContentAtAppendLeft: "prelude" "content_at_append_left" Global;
    ///
    /// `content_at_append_right` of the prelude, a step of the contents.
    PreludeContentAtAppendRight: "prelude" "content_at_append_right" Global;
    ///
    /// `content_at_replicate` of the prelude, a step of the contents.
    PreludeContentAtReplicate: "prelude" "content_at_replicate" Global;
    ///
    /// `content_at_contents` of the prelude, a step of the contents.
    PreludeContentAtContents: "prelude" "content_at_contents" Global;
    ///
    /// `content_at_take` of the prelude, a step of the contents.
    PreludeContentAtTake: "prelude" "content_at_take" Global;
    ///
    /// `take_one` of the prelude: a range of one cell holds that cell.
    PreludeTakeOne: "prelude" "take_one" Global;
    ///
    /// `drop_one` of the prelude: dropping one more is dropping the next.
    PreludeDropOne: "prelude" "drop_one" Global;
    ///
    /// `append_take_drop` of the prelude: the two pieces of a cut by
    /// range, mended as they were cut, are the list.
    PreludeAppendTakeDrop: "prelude" "append_take_drop" Global;
    ///
    /// `mend_cell` of the prelude: the pieces of a cut around one cell,
    /// mended as they were cut, are the list.
    PreludeMendCell: "prelude" "mend_cell" Global;
    ///
    /// `mend_update` of the prelude: mended with the cell changed, they
    /// are the list with that cell written.
    PreludeMendUpdate: "prelude" "mend_update" Global;
    ///
    /// `mend_update_after` of the prelude: mended with a cell after the one
    /// taken changed too, that change comes out of the mend.
    PreludeMendUpdateAfter: "prelude" "mend_update_after" Global;
    ///
    /// `mend_same` of the prelude: the pieces around a cell, with that cell
    /// two equal contents, are equal.
    PreludeMendSame: "prelude" "mend_same" Global;
    ///
    /// `updated_alike` of the prelude: two equal lists written at one index
    /// are equal.
    PreludeUpdatedAlike: "prelude" "updated_alike" Global;
    ///
    /// `array_eq` of the prelude: an equation between two lists is one
    /// between the arrays they are.
    PreludeArrayEq: "prelude" "array_eq" Global;
    ///
    /// `drop_drop` of the prelude: the back of a back is a back of the
    /// list.
    PreludeDropDrop: "prelude" "drop_drop" Global;
    ///
    /// `mend_range` of the prelude: the three pieces of a cut around a
    /// range, mended as they were cut, are the list.
    PreludeMendRange: "prelude" "mend_range" Global;
    ///
    /// `content_at_drop` of the prelude, a step of the contents.
    PreludeContentAtDrop: "prelude" "content_at_drop" Global;
    ///
    /// `length_update` of the prelude, a step of the contents.
    PreludeLengthUpdate: "prelude" "length_update" Global;
    ///
    /// `cons_same`, `append_assoc` and `append_same` of the prelude: the
    /// steps of the proof that a trace of the `Host` is `append(did, done)`
    /// (`lang.md` 4.2).
    PreludeConsSame: "prelude" "cons_same" Global;
    PreludeAppendAssoc: "prelude" "append_assoc" Global;
    PreludeAppendSame: "prelude" "append_same" Global;
    /// `append_nil_front` of the prelude: a step of the trace of the Host.
    PreludeAppendNilFront: "prelude" "append_nil_front" Global;
    /// `append_cons_front` of the prelude: a step of the trace of the Host.
    PreludeAppendConsFront: "prelude" "append_cons_front" Global;
    ///
    /// `length_append` of the prelude, a step of the contents.
    PreludeLengthAppend: "prelude" "length_append" Global;
    ///
    /// `length_take` of the prelude, a step of the contents.
    PreludeLengthTake: "prelude" "length_take" Global;
    ///
    /// `length_take_any` of the prelude: the length of a `take`, with no
    /// premise (`lang.md` 2.10).
    PreludeLengthTakeAny: "prelude" "length_take_any" Global;
    ///
    /// `length_drop` of the prelude, a step of the contents.
    PreludeLengthDrop: "prelude" "length_drop" Global;
    ///
    /// `length_contents` of the prelude, a step of the contents.
    PreludeLengthContents: "prelude" "length_contents" Global;
    ///
    /// `length_replicate` of the prelude, a step of the contents.
    PreludeLengthReplicate: "prelude" "length_replicate" Global;
    ///
    /// `length_set_nth` of the prelude, a step of the contents.
    PreludeLengthSetNth: "prelude" "length_set_nth" Global;
    ///
    /// `set_nth_append` of the prelude, a step of the contents.
    PreludeSetNthAppend: "prelude" "set_nth_append" Global;
    PreludeBool: "prelude" "Bool" Type;
    PreludeScalar: "prelude" "Scalar" Type;
    ///
    /// `Layout` of the prelude, the type of its result.
    PreludeLayout: "prelude" "Layout" Type;
    ///
    /// `layout` of the prelude, the layout of a type as data: declared with
    /// no body, and computed by the checker (`lang.md` 2.10, section 5).
    PreludeLayoutOf: "prelude" "layout" Global;
    ///
    /// `rep` of the prelude, a value seen through the layout of its type:
    /// declared with no body, and computed by the checker (`lang.md` 2.10).
    PreludeRep: "prelude" "rep" Global;
    ///
    /// `Rep` of the prelude, the type of a value seen through a layout.
    PreludeRepOf: "prelude" "Rep" Global;
    ///
    /// `rep_cells` of the prelude, the cells of an array seen so.
    PreludeRepCells: "prelude" "rep_cells" Global;
    ///
    /// `Byte` of the prelude, one byte (`lang.md` 2.10).
    PreludeByte: "prelude" "Byte" Global;
    ///
    /// `held` of the prelude: a value the program has in hand is filled
    /// (`lang.md` 2.10). The kernel takes it of such a value alone.
    PreludeHeld: "prelude" "held" Global;
    PreludeFilledNoArray: "prelude" "filled_no_array" Global;
    PreludeSolidNoArray: "prelude" "solid_no_array" Global;
    PreludeFilledCons: "prelude" "filled_cons" Global;
    PreludeFilledAppend: "prelude" "filled_append" Global;
    PreludeFilledContents: "prelude" "filled_contents" Global;
    PreludeFilledReplicate: "prelude" "filled_replicate" Global;
    PreludeFilledTake: "prelude" "filled_take" Global;
    PreludeFilledDrop: "prelude" "filled_drop" Global;
    PreludeFilledUpdate: "prelude" "filled_update" Global;
    PreludeHasArray: "prelude" "has_array" Global;
    ///
    /// `filled_at` of the prelude: a cell of full cells, at an index inside
    /// them, is full (`lang.md` 3.1).
    PreludeFilledAt: "prelude" "filled_at" Global;
    ///
    /// `nth` of the prelude, the element of a list at an index.
    PreludeNth: "prelude" "nth" Global;
    ///
    /// `filled_nth` of the prelude: an element of filled values, at an index
    /// inside them, is filled (`lang.md` 3.1).
    PreludeFilledNth: "prelude" "filled_nth" Global;
    ///
    /// `full_parts` of the prelude: a full content taken apart into its
    /// value, the proof that the value is filled, and the equation with
    /// `.Init` of it (`lang.md` 4.6).
    PreludeFullParts: "prelude" "full_parts" Global;
    ///
    /// Its `zero` constructor.
    PreludeNatCtorZero: "prelude" "Zero" Ctor(PreludeNat);
    ///
    /// Its `succ` constructor.
    PreludeNatCtorSucc: "prelude" "Succ" Ctor(PreludeNat);
    ///
    /// Its `acc` constructor, which a loop body takes apart to reach `below`.
    PreludeAccCtorAcc: "prelude" "Accessible" Ctor(PreludeAcc);
    ///
    /// `.Uninit`, the constructor of an empty cell, of `Content`.
    PreludeContentCtorUninit: "prelude" "Uninit" Ctor(PreludeContent);
    ///
    /// `.Init`, the constructor of a full cell, of `Content`. A value where a
    /// `Content` is expected is its `.Init`.
    PreludeContentCtorInit: "prelude" "Init" Ctor(PreludeContent);
    ///
    /// Its `Nil` constructor.
    PreludeListCtorNil: "prelude" "Nil" Ctor(PreludeList);
    ///
    /// Its `Cons` constructor.
    PreludeListCtorCons: "prelude" "Cons" Ctor(PreludeList);
    ///
    /// Its `.Full` constructor.
    PreludeFullCtorFull: "prelude" "Full" Ctor(PreludeFull);
    ///
    /// Its `.NonNegative` constructor, of a `Nat`.
    PreludeIntCtorNonNeg: "prelude" "NonNegative" Ctor(PreludeInt);
    ///
    /// Its `.Negative` constructor, of the `Nat` before the distance to zero:
    /// `.Negative(pred)` is `-(pred + 1)`.
    PreludeIntCtorNeg: "prelude" "Negative" Ctor(PreludeInt);
    ///
    /// `.Unit` of the prelude, the value of a record with no field seen so.
    PreludeUnitCtorUnit: "prelude" "Unit" Ctor(PreludeUnit);
    PreludeOptionCtorNone: "prelude" "None" Ctor(PreludeOption);
    PreludeOptionCtorSome: "prelude" "Some" Ctor(PreludeOption);
    PreludeResultCtorOk: "prelude" "Ok" Ctor(PreludeResult);
    PreludeResultCtorError: "prelude" "Error" Ctor(PreludeResult);
    ///
    /// `.Yes` of `Bool` of the prelude.
    PreludeBoolCtorYes: "prelude" "Yes" Ctor(PreludeBool);
    ///
    /// `.No` of `Bool`.
    PreludeBoolCtorNo: "prelude" "No" Ctor(PreludeBool);
    PreludeScalarCtorNumber: "prelude" "Number" Ctor(PreludeScalar);
    PreludeScalarCtorByte: "prelude" "Byte" Ctor(PreludeScalar);
    PreludeScalarCtorAddress: "prelude" "Address" Ctor(PreludeScalar);
    PreludeScalarCtorCode: "prelude" "Code" Ctor(PreludeScalar);
    PreludeLayoutCtorScalar: "prelude" "Scalar" Ctor(PreludeLayout);
    PreludeLayoutCtorArray: "prelude" "Array" Ctor(PreludeLayout);
    PreludeLayoutCtorUnaligned: "prelude" "Unaligned" Ctor(PreludeLayout);
    PreludeLayoutCtorRecord: "prelude" "Record" Ctor(PreludeLayout);
    PreludeLayoutCtorField: "prelude" "Field" Ctor(PreludeLayout);
    PreludeLayoutCtorErased: "prelude" "Erased" Ctor(PreludeLayout);
    PreludeLayoutCtorEnd: "prelude" "End" Ctor(PreludeLayout);
    PreludeLayoutCtorTagged: "prelude" "Tagged" Ctor(PreludeLayout);
    PreludeLayoutCtorUntagged: "prelude" "Untagged" Ctor(PreludeLayout);
    PreludeLayoutCtorChoice: "prelude" "Choice" Ctor(PreludeLayout);
    PreludeLayoutCtorLast: "prelude" "Last" Ctor(PreludeLayout);
    PreludeLayoutCtorNiche: "prelude" "Niche" Ctor(PreludeLayout);
    ///
    /// `Lex.LexFirst`: the first measure goes down.
    PreludeLexCtorFirst: "prelude" "LexFirst" Ctor(PreludeLex);
    ///
    /// `Lex.LexSecond`: the first measure stays and the second goes down.
    PreludeLexCtorSecond: "prelude" "LexSecond" Ctor(PreludeLex);
    // `machine.lus`
    ///
    /// `Integer` of `machine.lus`, the one declared former of the integer
    /// types: injective, as every declared former is (`lang.md` 2.11 and
    /// 3.4).
    MachineInteger: "machine" "Integer" Global;
    ///
    /// `Sign` of `machine.lus`, the type of the first key of `Integer`.
    MachineSign: "machine" "Sign" Type;
    ///
    /// `Width` of `machine.lus`, the type of the second key of `Integer`.
    MachineWidth: "machine" "Width" Type;
    ///
    /// `nat` of `machine.lus`, the value of an integer of an unsigned type
    /// as a `Nat`. Where the library declares the integer types by their
    /// keys it takes the width first (`lang.md` 2.11).
    MachineNat: "machine" "nat" Global;
    ///
    /// `pattern` of `machine.lus`, the bits of an integer as a `Nat`: what
    /// `lane` of a vector that `splat` or `insert` gives is (`lang.md`
    /// 2.10).
    MachinePattern: "machine" "pattern" Global;
    ///
    /// `nat_inj` of `machine.lus`, a lemma that reads an equality of two
    /// `u64` from the equality of their numbers: what `Not(Equal(u64, a, b))`
    /// means to decided arithmetic (`lang.md` 3.1).
    MachineNatInj: "machine" "nat_inj" Global;
    ///
    /// `int_inj` of `machine.lus`, the same for two integers of one type of
    /// either sign, from the equality of their values as `Int`. It takes the
    /// sign and the width before them, and a signed type cites it.
    MachineIntInj: "machine" "int_inj" Global;
    ///
    /// `nat_not_differ` of `machine.lus`, a lemma that reads `Not(Not(Equal(a,
    /// b)))` of two values of an unsigned type as the equality of their
    /// numbers: what the `.No` branch of `!=` means to decided arithmetic
    /// (`lang.md` 3.1).
    MachineNatNotDiffer: "machine" "nat_not_differ" Global;
    ///
    /// `int_not_differ` of `machine.lus`, the same of either sign, as the
    /// equality of their values as `Int`. It takes the sign and the width
    /// before them, and a signed type cites it.
    MachineIntNotDiffer: "machine" "int_not_differ" Global;
    ///
    /// `int` of `machine.lus`, the value of an integer of either sign as an
    /// `Int` (`lang.md` 2.11).
    MachineInt: "machine" "int" Global;
    ///
    /// `nat_op` of `machine.lus`, what an operation of arithmetic computes
    /// of two `Nat`: the function its `op` names (`lang.md` 2.11).
    MachineNatOp: "machine" "nat_op" Global;
    ///
    /// `int_op` of `machine.lus`, what an operation of arithmetic computes
    /// of two `Int`: the function its `op` names (`lang.md` 2.11).
    MachineIntOp: "machine" "int_op" Global;
    ///
    /// `IntegerLess` and `IntegerLessOrEqual` of `machine.lus`, the claims of `a < b` and of
    /// `a <= b` on two integers of one type (`lang.md` 2.12).
    MachineLess: "machine" "IntegerLess" Global;
    MachineLessEqual: "machine" "IntegerLessOrEqual" Global;
    MachineAddWrap: "machine" "wrapping_sum" Global;
    MachineSubWrap: "machine" "wrapping_difference" Global;
    MachineMulWrap: "machine" "wrapping_product" Global;
    MachineAddChecked: "machine" "checked_sum" Global;
    MachineSubChecked: "machine" "checked_difference" Global;
    MachineMulChecked: "machine" "checked_product" Global;
    MachineDivChecked: "machine" "checked_quotient" Global;
    MachineRemChecked: "machine" "checked_remainder" Global;
    MachineShlChecked: "machine" "checked_shift_left" Global;
    MachineShrChecked: "machine" "checked_shift_right" Global;
    MachineConvert: "machine" "convert" Global;
    MachineConvertChecked: "machine" "checked_convert" Global;
    MachineConvertWrap: "machine" "wrapping_convert" Global;
    MachineAddExact: "machine" "add_exact" Global;
    MachineSubExact: "machine" "sub_exact" Global;
    MachineMulExact: "machine" "mul_exact" Global;
    MachineDivExact: "machine" "div_exact" Global;
    MachineRemExact: "machine" "rem_exact" Global;
    MachineAnd: "machine" "and" Global;
    MachineOr: "machine" "or" Global;
    MachineXor: "machine" "xor" Global;
    MachineShl: "machine" "shift_left" Global;
    MachineShr: "machine" "shift_right" Global;
    MachineLt: "machine" "lt" Global;
    MachineLe: "machine" "le" Global;
    MachineEq: "machine" "eq" Global;
    MachineNe: "machine" "ne" Global;
    MachineNot: "machine" "not" Global;
    MachinePopcount: "machine" "count_ones" Global;
    MachineClz: "machine" "count_leading_zeros" Global;
    MachineCtz: "machine" "count_trailing_zeros" Global;
    MachineBswap: "machine" "swap_bytes" Global;
    MachineBitreverse: "machine" "reverse_bits" Global;
    MachineMin: "machine" "min" Global;
    MachineMax: "machine" "max" Global;
    MachineRotateLeft: "machine" "rotate_left" Global;
    MachineRotateRight: "machine" "rotate_right" Global;
    MachineMulWide: "machine" "wide_product" Global;
    MachineAddCarry: "machine" "sum_with_carry" Global;
    MachineSubBorrow: "machine" "difference_with_borrow" Global;
    ///
    /// Its `.Unsigned` constructor.
    MachineSignCtorUnsigned: "machine" "Unsigned" Ctor(MachineSign);
    ///
    /// Its `.Signed` constructor.
    MachineSignCtorSigned: "machine" "Signed" Ctor(MachineSign);
    MachineWidthCtorW8: "machine" "W8" Ctor(MachineWidth);
    MachineWidthCtorW16: "machine" "W16" Ctor(MachineWidth);
    MachineWidthCtorW32: "machine" "W32" Ctor(MachineWidth);
    MachineWidthCtorW64: "machine" "W64" Ctor(MachineWidth);
    // `floats.lus`
    ///
    /// `Float` of `floats.lus`, the one declared former of the float types:
    /// a layout of the backend's table (`lang.md` 2.11 and section 5).
    FloatsFloat: "floats" "Float" Global;
    ///
    /// `Precision` of `floats.lus`, the type of the key of `Float`.
    FloatsPrecision: "floats" "Precision" Type;
    FloatsPrecisionCtorSingle: "floats" "Single" Ctor(FloatsPrecision);
    FloatsPrecisionCtorDouble: "floats" "Double" Ctor(FloatsPrecision);
    ///
    /// `bits_of` of `floats.lus`, the number the bits of a float spell: of
    /// a float literal, its bits (`lang.md` 2.11).
    FloatsBitsOf: "floats" "bits_of" Global;
    ///
    /// `Before`, `BeforeOrSame` and `Same` of `floats.lus`, the claims of
    /// `a < b`, `a <= b` and `a == b` on two floats (`lang.md` 2.12).
    FloatsBefore: "floats" "Before" Global;
    FloatsNotAfter: "floats" "BeforeOrSame" Global;
    FloatsSame: "floats" "Same" Global;
    FloatsToBits: "floats" "to_bits" Global;
    FloatsFromBits: "floats" "from_bits" Global;
    FloatsNegate: "floats" "negate" Global;
    FloatsAbs: "floats" "absolute" Global;
    FloatsCopysign: "floats" "copy_sign" Global;
    FloatsIsNegative: "floats" "is_negative" Global;
    FloatsIsNan: "floats" "is_nan" Global;
    FloatsIsInfinite: "floats" "is_infinite" Global;
    FloatsIsZero: "floats" "is_zero" Global;
    FloatsIsSubnormal: "floats" "is_subnormal" Global;
    FloatsLess: "floats" "less" Global;
    FloatsLessEqual: "floats" "less_equal" Global;
    FloatsEqual: "floats" "equal" Global;
    FloatsNotEqual: "floats" "not_equal" Global;
    FloatsToInteger: "floats" "to_integer" Global;
    FloatsFromInteger: "floats" "from_integer" Global;
    FloatsSum: "floats" "sum" Global;
    FloatsDifference: "floats" "difference" Global;
    FloatsProduct: "floats" "product" Global;
    FloatsQuotient: "floats" "quotient" Global;
    FloatsSquareRoot: "floats" "square_root" Global;
    FloatsFusedMultiplyAdd: "floats" "fused_multiply_add" Global;
    FloatsToPrecision: "floats" "to_precision" Global;
    // `simd.lus`
    ///
    /// `Vector` of `simd.lus`, the one declared former of the vector types:
    /// a layout of the backend's table (`lang.md` 2.11 and section 5).
    SimdVector: "simd" "Vector" Global;
    ///
    /// `Lanes` of `simd.lus`, the type of the count of lanes of `Vector`.
    SimdLanes: "simd" "Lanes" Type;
    SimdLanesCtorX2: "simd" "X2" Ctor(SimdLanes);
    SimdLanesCtorX4: "simd" "X4" Ctor(SimdLanes);
    SimdLanesCtorX8: "simd" "X8" Ctor(SimdLanes);
    SimdLanesCtorX16: "simd" "X16" Ctor(SimdLanes);
    SimdLanesCtorX32: "simd" "X32" Ctor(SimdLanes);
    SimdLanesCtorX64: "simd" "X64" Ctor(SimdLanes);
    ///
    /// `vector_bits` of `simd.lus`, the number the lanes of a vector spell,
    /// lane 0 lowest: what `rep` gives the bytes of (`lang.md` 2.10).
    SimdVectorBits: "simd" "vector_bits" Global;
    ///
    /// `lane` of `simd.lus`, the bits of one lane as a `Nat`. It computes on
    /// what `splat` and `insert` give, at a closed lane below the count
    /// (`lang.md` 2.10).
    SimdLane: "simd" "lane" Global;
    SimdSplat: "simd" "splat" Global;
    SimdExtract: "simd" "extract" Global;
    SimdInsert: "simd" "insert" Global;
    SimdShuffle: "simd" "shuffle" Global;
    SimdAddWrap: "simd" "wrapping_sum" Global;
    SimdSubWrap: "simd" "wrapping_difference" Global;
    SimdMulWrap: "simd" "wrapping_product" Global;
    SimdMin: "simd" "min" Global;
    SimdMax: "simd" "max" Global;
    SimdAnd: "simd" "and" Global;
    SimdOr: "simd" "or" Global;
    SimdXor: "simd" "xor" Global;
    SimdNot: "simd" "not" Global;
    SimdShl: "simd" "shift_left" Global;
    SimdShr: "simd" "shift_right" Global;
    SimdRotateLeft: "simd" "rotate_left" Global;
    SimdRotateRight: "simd" "rotate_right" Global;
    SimdPopcount: "simd" "count_ones" Global;
    SimdClz: "simd" "count_leading_zeros" Global;
    SimdCtz: "simd" "count_trailing_zeros" Global;
    SimdBswap: "simd" "swap_bytes" Global;
    SimdBitreverse: "simd" "reverse_bits" Global;
    SimdLt: "simd" "lt" Global;
    SimdEq: "simd" "eq" Global;
    SimdSelect: "simd" "select" Global;
    SimdReduceAdd: "simd" "reduce_sum" Global;
    SimdReduceAnd: "simd" "reduce_and" Global;
    SimdReduceOr: "simd" "reduce_or" Global;
    SimdReduceXor: "simd" "reduce_xor" Global;
    SimdReduceMin: "simd" "reduce_minimum" Global;
    SimdReduceMax: "simd" "reduce_maximum" Global;
    SimdLoadLanes: "simd" "load_lanes" Global;
    SimdLoadLanesAligned: "simd" "load_lanes_aligned" Global;
    SimdStoreLanes: "simd" "store_lanes" Global;
    SimdStoreLanesAligned: "simd" "store_lanes_aligned" Global;
    // `memory.lus`
    ///
    /// `static` of `memory.lus`, which makes a cell of static memory as the
    /// value of a definition at the top level (`lang.md` 2.2 and 2.15).
    MemoryStatic: "memory" "static" Global;
    ///
    /// `checker_heap` of `memory.lus`, which gives the `Heap` of the
    /// checker's memory (`lang.md` 2.15).
    MemoryCheckerHeap: "memory" "checker_heap" Global;
    ///
    /// `close_checker_heap` of `memory.lus`, which takes it back.
    MemoryCloseCheckerHeap: "memory" "close_checker_heap" Global;
    ///
    /// `eq_ref` of `memory.lus`, what `a == b` stands for on two addresses
    /// (`lang.md` 2.12).
    MemoryEqRef: "memory" "eq_ref" Global;
    ///
    /// `ne_ref` of `memory.lus`, what `a != b` stands for on two addresses.
    MemoryNeRef: "memory" "ne_ref" Global;
    ///
    /// `Part` of `memory.lus`, the positive rationals: how much of a right a
    /// token is, written as a continued fraction (`lang.md` 2.10).
    MemoryPart: "memory" "Part" Type;
    ///
    /// `Part.Whole`: the part `n + 1`.
    MemoryPartCtorWhole: "memory" "Whole" Ctor(MemoryPart);
    ///
    /// `Part.Frac`: the part `whole + 1/rest`, with `rest` above 1.
    MemoryPartCtorFrac: "memory" "Frac" Ctor(MemoryPart);
    ///
    /// `Above` of `memory.lus`, the rationals above 1, the tail of a part.
    MemoryAbove: "memory" "Above" Type;
    ///
    /// `Above.Last`: `n + 2`.
    MemoryAboveCtorLast: "memory" "Last" Ctor(MemoryAbove);
    ///
    /// `Above.More`: `n + 1 + 1/rest`, with `rest` above 1.
    MemoryAboveCtorMore: "memory" "More" Ctor(MemoryAbove);
    ///
    /// `part_sum` of `memory.lus`, the sum of two parts.
    MemoryPartSum: "memory" "part_sum" Global;
    ///
    /// `part_half` of `memory.lus`, the half of a part.
    MemoryPartHalf: "memory" "part_half" Global;
    ///
    /// `part_of` of `memory.lus`, the product of two parts: the part of a
    /// token held inside a content whose access has a part.
    MemoryPartOf: "memory" "part_of" Global;
    ///
    /// `PartLe` of `memory.lus`, the order of parts.
    MemoryPartLe: "memory" "PartLe" Global;
    ///
    /// `PartLt` of `memory.lus`, the strict order of parts.
    MemoryPartLt: "memory" "PartLt" Global;
    ///
    /// `size` of `memory.lus`, the size of a type in bytes.
    MemorySize: "memory" "size" Global;
    ///
    /// `address` of `memory.lus`, the number of an address (`lang.md`
    /// 2.10).
    MemoryAddress: "memory" "address" Global;
    ///
    /// `align` of `memory.lus`, the alignment of a type in bytes
    /// (`lang.md` 2.10).
    MemoryAlign: "memory" "align" Global;
    ///
    /// `size_word` of `memory.lus`, the size of a type as a word of the
    /// program, which the backend fills in at each instance.
    MemorySizeWord: "memory" "size_word" Global;
    ///
    /// `align_word` of `memory.lus`, the alignment of a type as a word of the
    /// program, which the backend fills in at each instance.
    MemoryAlignWord: "memory" "align_word" Global;
    ///
    /// `Ref` of `memory.lus`, the former of the type of an address: one word,
    /// never null, of class `free` whatever it points to (`lang.md` 2.10).
    MemoryRef: "memory" "Ref" Global;
    ///
    /// `Access` of `memory.lus`, the token that is the right to use a cell
    /// (`lang.md` 2.10).
    MemoryAccess: "memory" "Access" Global;
    ///
    /// `Alloc` of `memory.lus`, the token that is the right to free an
    /// allocation (`lang.md` 4.2).
    MemoryAlloc: "memory" "Alloc" Global;
    ///
    /// `Allocator` of `memory.lus`, the record of an allocator, whose field
    /// `Owned` is the right to free a cell it gave (`lang.md` 4.7).
    MemoryAllocator: "memory" "Allocator" Type;
    ///
    /// `Frozen` of `memory.lus`, the fact that a part of the access to a
    /// cell is gone for good (`lang.md` 4.6).
    MemoryFrozen: "memory" "Frozen" Global;
    ///
    /// `Shell` of `memory.lus`, what is left of the access to a record when
    /// its fields are taken. Only the cut by field makes one and only the
    /// mend takes one.
    MemoryShell: "memory" "Shell" Global;
    ///
    /// `Gave` of `memory.lus`, the tokens a cut gave out as the `taken` of
    /// a `Shell` names them, a type that nothing has (`lang.md` 2.10).
    MemoryGave: "memory" "Gave" Global;
    ///
    /// `read` of `memory.lus`, a read at a type of class `free`: what `p.deref`
    /// stands for where a value is expected (`lang.md` 2.10).
    MemoryRead: "memory" "read" Global;
    ///
    /// `move_out` of `memory.lus`, a read at any other type.
    MemoryMoveOut: "memory" "move_out" Global;
    ///
    /// `write` of `memory.lus`, a write over `.Uninit`: what `mut p.deref = e`
    /// stands for.
    MemoryWrite: "memory" "write" Global;
    ///
    /// `read_at` of `memory.lus`, `read` at an index.
    MemoryReadAt: "memory" "read_at" Global;
    ///
    /// `move_out_at` of `memory.lus`, `move_out` at an index.
    MemoryMoveOutAt: "memory" "move_out_at" Global;
    ///
    /// `write_at` of `memory.lus`, `write` at an index.
    MemoryWriteAt: "memory" "write_at" Global;
    ///
    /// `at_cell` of `memory.lus`, the address of one cell of an array.
    MemoryAtCell: "memory" "at_cell" Global;
    ///
    /// `at_offset` of `memory.lus`, the address of a range of an array.
    MemoryAtOffset: "memory" "at_offset" Global;
    ///
    /// `retype` of `memory.lus`, the same address at another type
    /// (`lang.md` 2.10).
    MemoryRetype: "memory" "retype" Global;
    ///
    /// `index` of `memory.lus`, what `x[i].ref` stands for.
    MemoryIndex: "memory" "index" Global;
    ///
    /// `slice` of `memory.lus`, the address of a range of an array.
    MemorySlice: "memory" "slice" Global;
    ///
    /// `alloca` of `memory.lus`, an array in the frame whose length runs.
    MemoryAlloca: "memory" "alloca" Global;
    ///
    /// `offset_of_offset` of `memory.lus`, a law of addresses: a range of a
    /// range is a range of the array.
    MemoryOffsetOfOffset: "memory" "offset_of_offset" Global;
    ///
    /// `cell_of_offset` of `memory.lus`, a law of addresses: a cell of a
    /// range is a cell of the array.
    MemoryCellOfOffset: "memory" "cell_of_offset" Global;
    ///
    /// `forget` of `memory.lus`, the move that empties a content of class
    /// `free` (`lang.md` 2.10).
    MemoryForget: "memory" "forget" Global;
    ///
    /// `forget_at` of `memory.lus`, `forget` at one cell of an array.
    MemoryForgetAt: "memory" "forget_at" Global;
    ///
    /// `spread` of `memory.lus`, the move from an empty array to its empty
    /// cells.
    MemorySpread: "memory" "spread" Global;
    ///
    /// `gather` of `memory.lus`, the move from empty cells to an empty array.
    MemoryGather: "memory" "gather" Global;
    ///
    /// `split_part` of `memory.lus`, the split of an access by part
    /// (`lang.md` 4.6).
    MemorySplitPart: "memory" "split_part" Global;
    ///
    /// `join_part` of `memory.lus`, the join of two parts of an access.
    MemoryJoinPart: "memory" "join_part" Global;
    ///
    /// `cut` of `memory.lus`, the cut of an access to an array at an index.
    MemoryCut: "memory" "cut" Global;
    ///
    /// `mend` of `memory.lus`, the mend of the accesses to two ranges.
    MemoryMend: "memory" "mend" Global;
    ///
    /// `as_cell` of `memory.lus`, the access to an array of one cell as the
    /// access to that cell.
    MemoryAsCell: "memory" "as_cell" Global;
    ///
    /// `as_array` of `memory.lus`, the other way.
    MemoryAsArray: "memory" "as_array" Global;
    ///
    /// `freeze` of `memory.lus`, which gives a part of an access up for the
    /// fact `Frozen`.
    MemoryFreeze: "memory" "freeze" Global;
    ///
    /// `thaw` of `memory.lus`, which reads through a `Frozen`.
    MemoryThaw: "memory" "thaw" Global;
    ///
    /// `split_alloc` of `memory.lus`, the split of an `Alloc` by part.
    MemorySplitAlloc: "memory" "split_alloc" Global;
    ///
    /// `join_alloc` of `memory.lus`, the join of two parts of an `Alloc`.
    MemoryJoinAlloc: "memory" "join_alloc" Global;
    ///
    /// `bounded` of `memory.lus`, the fact that the part of an access held
    /// is at most 1 (`lang.md` 4.6).
    MemoryBounded: "memory" "bounded" Global;
    ///
    /// `apart` of `memory.lus`, the fact that two accesses whose parts sum
    /// above 1 are at two addresses.
    MemoryApart: "memory" "apart" Global;
    ///
    /// `apart_ranges` of `memory.lus`, the same of two ranges of one array.
    MemoryApartRanges: "memory" "apart_ranges" Global;
    ///
    /// `agree` of `memory.lus`, the fact that two parts of one address hold
    /// the same content.
    MemoryAgree: "memory" "agree" Global;
    ///
    /// `below_frozen` of `memory.lus`, the fact that every part held of a
    /// frozen cell is below 1.
    MemoryBelowFrozen: "memory" "below_frozen" Global;
    ///
    /// `placed` of `memory.lus`, the fact that the address of an access is
    /// aligned for its type, is not null and is inside its allocation.
    MemoryPlaced: "memory" "placed" Global;
    ///
    /// `allocate` of `memory.lus`, which gives a new cell of the heap: it has
    /// an equation in the checker's memory (`lang.md` 2.15).
    MemoryAllocFunction: "memory" "allocate" Global;
    ///
    /// `allocate_array` of `memory.lus`, which gives a new array of the heap.
    MemoryAllocArray: "memory" "allocate_array" Global;
    ///
    /// `resize_array` of `memory.lus`, `realloc`.
    MemoryResizeArray: "memory" "resize_array" Global;
    ///
    /// `deallocate` of `memory.lus`, which ends a cell of the heap.
    MemoryFree: "memory" "deallocate" Global;
    ///
    /// `deallocate_array` of `memory.lus`, which ends an array of the heap.
    MemoryFreeArray: "memory" "deallocate_array" Global;
    MemoryFreeLibc: "memory" "deallocate_libc" Global;
    ///
    /// `move_array` of `memory.lus`, `memmove` into an empty array.
    MemoryMoveArray: "memory" "move_array" Global;
    MemoryWithAddress: "memory" "with_address" Global;
    MemoryExpose: "memory" "expose" Global;
    MemoryFromExposed: "memory" "from_exposed" Global;
    MemoryExposed: "memory" "Exposed" Global;
    ///
    /// `Aligned` of `memory.lus`, which a fact of `placed` speaks of.
    MemoryAligned: "memory" "Aligned" Global;
    // `bytes.lus`
    ///
    /// `Unaligned` of `bytes.lus`: a type at alignment 1 (`lang.md`
    /// section 5).
    BytesUnaligned: "bytes" "Unaligned" Global;
    ///
    /// `pack` of `bytes.lus`, a value at alignment 1.
    BytesPack: "bytes" "pack" Global;
    ///
    /// `bytes_of` of `bytes.lus`, the address of the bytes of a cell
    /// (`lang.md` 2.10).
    BytesBytesOf: "bytes" "bytes_of" Global;
    ///
    /// `value_at` of `bytes.lus`, the address of a cell over bytes.
    BytesValueAt: "bytes" "value_at" Global;
    ///
    /// `value_at_bytes_of` of `bytes.lus`, the law that the cell over the
    /// bytes of a cell is that cell.
    BytesValueAtBytesOf: "bytes" "value_at_bytes_of" Global;
    ///
    /// `bytes_of_value_at` of `bytes.lus`, the law that the bytes of the
    /// cell over some bytes are those bytes (`lang.md` 2.10).
    BytesBytesOfValueAt: "bytes" "bytes_of_value_at" Global;
    ///
    /// `from_to_bytes` of `bytes.lus`, the law that the value the bytes of
    /// a value are is that value.
    BytesFromToBytes: "bytes" "from_to_bytes" Global;
    ///
    /// `aligned_bytes` of `bytes.lus`, the lemma that the bytes of a cell
    /// are aligned for its type where the cell is.
    BytesAlignedBytes: "bytes" "aligned_bytes" Global;
    ///
    /// `Valid` of `bytes.lus`: bytes that are a value of a type, a type of
    /// one constructor (`lang.md` 3.5).
    BytesValid: "bytes" "Valid" Type;
    ///
    /// Its constructor, of the value and the proofs.
    BytesValidCtorValid: "bytes" "Valid" Ctor(BytesValid);
    ///
    /// `address_rep` of `bytes.lus`, what `rep` gives of an address.
    BytesAddressRep: "bytes" "address_rep" Global;
    ///
    /// `low_byte` of `bytes.lus`, the lowest byte of a number, which
    /// computes on a literal.
    BytesLowByte: "bytes" "low_byte" Global;
    ///
    /// `held_bounded` of `bytes.lus`: a value in hand has every address
    /// bounded.
    BytesHeldBounded: "bytes" "held_bounded" Global;
    BytesFromNumbers: "bytes" "from_numbers" Global;
    BytesAddressAs: "bytes" "address_as" Global;
    BytesReadNumbers: "bytes" "read_numbers" Global;
    BytesReadNumbersAt: "bytes" "read_numbers_at" Global;
    BytesReadAddress: "bytes" "read_address" Global;
    BytesBoundedAs: "bytes" "bounded_as" Global;
    BytesBoundedSmaller: "bytes" "bounded_smaller" Global;
    BytesBounded: "bytes" "Bounded" Global;
    BytesBoundedScalar: "bytes" "BoundedScalar" Global;
    BytesBytesLen: "bytes" "bytes_len" Global;
    BytesReadsToBytes: "bytes" "reads_to_bytes" Global;
    BytesNumberAt: "bytes" "number_at" Global;
    BytesReadNumberAt: "bytes" "read_number_at" Global;
    BytesExactToBytes: "bytes" "exact_to_bytes" Global;
    ///
    /// `plain_array` of `bytes.lus`, the lemma that an array of a type of
    /// which every list of numbers is a value is such a type too: the proof
    /// of `Valid` at an array over numbers (`lang.md` 3.5).
    BytesPlainArray: "bytes" "plain_array" Global;
    ///
    /// `Kept` of `bytes.lus`: bytes that an access at a part may become a
    /// cell of a type over, a type of two constructors (`lang.md` 3.5).
    BytesKept: "bytes" "Kept" Type;
    ///
    /// Its constructor at part 1.
    BytesKeptAlone: "bytes" "Alone" Ctor(BytesKept);
    ///
    /// Its constructor of a filled value whose bytes they are.
    BytesKeptExact: "bytes" "Exact" Ctor(BytesKept);
    ///
    /// `numbers` of `bytes.lus`, the bytes that a list of `u8` is.
    BytesNumbers: "bytes" "numbers" Global;
    ///
    /// `to_bytes` of `bytes.lus`, the bytes that a value is.
    BytesToBytes: "bytes" "to_bytes" Global;
    ///
    /// `content_bytes` of `bytes.lus`, the bytes of the content of a cell.
    BytesContentBytes: "bytes" "content_bytes" Global;
    ///
    /// `number` of `bytes.lus`, the byte that is a number.
    BytesNumber: "bytes" "number" Global;
    ///
    /// `piece` of `bytes.lus`, one byte of an address.
    BytesPiece: "bytes" "piece" Global;
    ///
    /// `integer_bytes` of `bytes.lus`, the bytes of an integer: what `rep`
    /// gives of one.
    BytesIntegerBytes: "bytes" "integer_bytes" Global;
    ///
    /// `digits` of `bytes.lus`, the first bytes of a number, the lowest
    /// first: what `rep` gives of a float, of its bits.
    BytesDigits: "bytes" "digits" Global;
    ///
    /// `as_bytes` of `bytes.lus`, the move from the access to a cell to the
    /// access to its bytes (`lang.md` 4.6).
    BytesAsBytes: "bytes" "as_bytes" Global;
    ///
    /// `as_full_bytes` of `bytes.lus`, the same move below part 1, from a
    /// cell that holds a value.
    BytesAsFullBytes: "bytes" "as_full_bytes" Global;
    ///
    /// `as_value` of `bytes.lus`, the move from the access to bytes that
    /// are a value to the access to the cell.
    BytesAsValue: "bytes" "as_value" Global;
    ///
    /// `as_uninit` of `bytes.lus`, the same move over bytes that nothing
    /// defined.
    BytesAsUninit: "bytes" "as_uninit" Global;
    BytesValue: "bytes" "value" Global;
    BytesUnpack: "bytes" "unpack" Global;
    BytesCopyBytes: "bytes" "copy_bytes" Global;
    BytesFreezeBytes: "bytes" "freeze_bytes" Global;
    // `effects.lus`
    ///
    /// `Str` of `effects.lus`, the type of a string literal.
    EffectsStr: "effects" "Str" Global;
    ///
    /// The token `main` takes and gives back (`lang.md` 5).
    EffectsHost: "effects" "Host" Global;
    EffectsPuts: "effects" "puts" Global;
    ///
    /// `Blocking` of `effects.lus`, the right to wait on another agent, of
    /// which `main` holds one from its first statement (`lang.md` 4.2).
    EffectsBlocking: "effects" "Blocking" Global;
    EffectsExit: "effects" "exit" Global;
    ///
    /// `Exited` of `effects.lus`, what `exit` gives: a type with no
    /// constructor that the program never takes apart (`lang.md` 4.2).
    EffectsExited: "effects" "Exited" Type;
    // `device.lus`
    ///
    /// `Device` of `device.lus`, the right to use a register of the
    /// hardware: a `tracked type` with no field (`lang.md` 4.2).
    DeviceDevice: "device" "Device" Type;
    ///
    /// Its one constructor, which `device.lus` does not export. The
    /// checker makes the `Device` of each declared value with it
    /// (`lang.md` 4.2).
    DeviceDeviceCtorDevice: "device" "Device" Ctor(DeviceDevice);
    ///
    /// `split_device` of `device.lus`, the split of a `Device` by part.
    DeviceSplitDevice: "device" "split_device" Global;
    ///
    /// `join_device` of `device.lus`, the join of two parts of a `Device`.
    DeviceJoinDevice: "device" "join_device" Global;
    ///
    /// `cut_device` of `device.lus`, the cut of the `Device` of an array at
    /// an index (`lang.md` 4.6).
    DeviceCutDevice: "device" "cut_device" Global;
    ///
    /// `mend_device` of `device.lus`, the mend of the `Device`s of two
    /// ranges.
    DeviceMendDevice: "device" "mend_device" Global;
    ///
    /// `as_cell_device` of `device.lus`, the `Device` of an array of one
    /// register as the `Device` of that register.
    DeviceAsCellDevice: "device" "as_cell_device" Global;
    ///
    /// `as_array_device` of `device.lus`, the other way.
    DeviceAsArrayDevice: "device" "as_array_device" Global;
    DeviceRead: "device" "read" Global;
    DeviceWrite: "device" "write" Global;
    // `threads.lus`
    ThreadsSpawn: "threads" "spawn" Global;
    ///
    /// `Thread` of `threads.lus`, the handle of a thread: one word, the
    /// address of the block of the thread (`lang.md` section 5).
    ThreadsThread: "threads" "Thread" Global;
    ThreadsJoin: "threads" "join" Global;
    // `invariant.lus`
    ///
    /// `Mask` of `invariant.lus`, the right of a thread to open the
    /// invariants below a bound (`lang.md` 4.8).
    InvariantMask: "invariant" "Mask" Global;
    ///
    /// `Bound` of `invariant.lus`, the bound of a `Mask`.
    InvariantBound: "invariant" "Bound" Type;
    ///
    /// Its `Top` constructor, above every level: the `Mask` of a thread
    /// whose invariants are all closed.
    InvariantBoundCtorTop: "invariant" "Top" Ctor(InvariantBound);
    ///
    /// Its `At` constructor, the bound of a level.
    InvariantBoundCtorAt: "invariant" "At" Ctor(InvariantBound);
    ///
    /// `first` of `invariant.lus`, the thread that runs `main`.
    InvariantFirst: "invariant" "first" Global;
    InvariantCreate: "invariant" "create" Global;
    ///
    /// `Invariant` of `invariant.lus`, the fact of an invariant.
    InvariantInvariant: "invariant" "Invariant" Global;
    ///
    /// `Opened` of `invariant.lus`, what `open` gives and `close` takes:
    /// while one of an `.Atomic` or a `.Sequential` invariant is held, at
    /// most one atomic instruction runs (`lang.md` 4.8).
    InvariantOpened: "invariant" "Opened" Global;
    ///
    /// `Kind` of `invariant.lus`, the kind of an invariant.
    InvariantKind: "invariant" "Kind" Type;
    ///
    /// `Stake` of `invariant.lus`, the right to cancel an invariant, a
    /// token with a part (`lang.md` 4.8).
    InvariantStake: "invariant" "Stake" Global;
    ///
    /// `split_stake` of `invariant.lus`, the split of a `Stake` by part.
    InvariantSplitStake: "invariant" "split_stake" Global;
    ///
    /// `join_stake` of `invariant.lus`, the join of two parts of a `Stake`.
    InvariantJoinStake: "invariant" "join_stake" Global;
    ///
    /// Its `Atomic` constructor.
    InvariantKindCtorAtomic: "invariant" "Atomic" Ctor(InvariantKind);
    ///
    /// Its `Sequential` constructor.
    InvariantKindCtorSequential: "invariant" "Sequential" Ctor(InvariantKind);
    InvariantPermanent: "invariant" "Permanent" Global;
    // `atomic.lus`
    ///
    /// `At` of `atomic.lus`: a type as a thread that has seen a view holds
    /// it, which is objective whatever the type is.
    AtomicAt: "atomic" "At" Global;
    ///
    /// `MemoryOrder` of `atomic.lus`, the memory order an instruction takes as a
    /// key (`lang.md` 4.10).
    AtomicOrder: "atomic" "MemoryOrder" Type;
    ///
    /// Its `Relaxed` constructor.
    AtomicOrderCtorRelaxed: "atomic" "Relaxed" Ctor(AtomicOrder);
    ///
    /// Its `Acquire` constructor.
    AtomicOrderCtorAcquire: "atomic" "Acquire" Ctor(AtomicOrder);
    ///
    /// Its `Release` constructor.
    AtomicOrderCtorRelease: "atomic" "Release" Ctor(AtomicOrder);
    ///
    /// Its `AcquireRelease` constructor.
    AtomicOrderCtorAcquireRelease: "atomic" "AcquireRelease" Ctor(AtomicOrder);
    ///
    /// Its `Sequential` constructor.
    AtomicOrderCtorSequential: "atomic" "Sequential" Ctor(AtomicOrder);
    AtomicLoad: "atomic" "load" Global;
    AtomicStore: "atomic" "store" Global;
    AtomicCompareExchange: "atomic" "compare_exchange" Global;
    AtomicRmw: "atomic" "rmw" Global;
    AtomicFence: "atomic" "fence" Global;
    AtomicSeqLoad: "atomic" "seq_load" Global;
    AtomicSeqStore: "atomic" "seq_store" Global;
    AtomicSeqCompareExchange: "atomic" "seq_compare_exchange" Global;
    AtomicSeqRmw: "atomic" "seq_rmw" Global;
    ///
    /// `rise_load` of `atomic.lus`, the load of a rising cell (`lang.md`
    /// 4.10).
    AtomicRiseLoad: "atomic" "rise_load" Global;
    ///
    /// `rise_store` of `atomic.lus`, the one write of a rising cell, a store
    /// at `.Release` or `.Sequential` (`lang.md` 4.10).
    AtomicRiseStore: "atomic" "rise_store" Global;
    ///
    /// `Seen` of `atomic.lus`, what a thread has seen of an atomic cell, a
    /// token with a part (`lang.md` 4.10).
    AtomicSeen: "atomic" "Seen" Global;
    ///
    /// `split_seen` of `atomic.lus`, the split of a `Seen` by part.
    AtomicSplitSeen: "atomic" "split_seen" Global;
    ///
    /// `join_seen` of `atomic.lus`, the join of two parts of a `Seen`.
    AtomicJoinSeen: "atomic" "join_seen" Global;
    AtomicCell: "atomic" "Cell" Global;
    AtomicSeqCell: "atomic" "SeqCell" Global;
    ///
    /// `RiseCell` of `atomic.lus`, a rising cell with its state, objective
    /// as a `Cell` is (`lang.md` 4.10).
    AtomicRiseCell: "atomic" "RiseCell" Global;
    AtomicWrote: "atomic" "Wrote" Global;
    AtomicIn: "atomic" "In" Global;
    AtomicTurn: "atomic" "Turn" Global;
    AtomicAcquires: "atomic" "Acquires" Global;
    AtomicReleases: "atomic" "Releases" Global;
    // `trade.lus`
    TradeMake: "trade" "make" Global;
    ///
    /// `Trade` of `trade.lus`, which records a bound as a `Mask` does.
    TradeTrade: "trade" "Trade" Global;
    // `prophecy.lus`
    ///
    /// `resolve` of `prophecy.lus`, which runs and compiles to nothing
    /// (`lang.md` 4.8).
    ProphecyResolve: "prophecy" "resolve" Global;
    ProphecyProphecy: "prophecy" "Prophecy" Global;
    // `logical.lus`
    GhostOwn: "logical" "Own" Global;
    // `driver.lus`
    ///
    /// `Future` of `driver.lus`, what a call of an async function gives: an
    /// `await` on a value of it runs the machine it names (`lang.md` 2.5).
    DriverFuture: "driver" "Future" Type;
    ///
    /// `Op` of `driver.lus`, the operation of a request: an `await` on a
    /// request whose operation it cannot see switches on its constructors
    /// (`lang.md` 2.5).
    DriverOp: "driver" "Op" Type;
    ///
    /// The traits of operations of the prelude, whose instances the table
    /// gives at the numbers of the language (`lang.md` 4.7).
    ///
    /// `decide_not` of the prelude, the decision of a negation from one of
    /// the claim, which `decide` takes where no instruction decides it.
    PreludeDecideNot: "prelude" "decide_not" Global;
    ///
    /// `Decision` of the prelude, the type of what `decide` gives.
    PreludeDecision: "prelude" "Decision" Type;
    ///
    /// `eq_int` of the prelude, the decision of the equality of two `Int`.
    PreludeEqInt: "prelude" "eq_int" Global;
    PreludeOrder: "prelude" "Order" Type;
    PreludeDecidableOrder: "prelude" "DecidableOrder" Type;
    PreludeDecidableEquality: "prelude" "DecidableEquality" Type;
    PreludeAddition: "prelude" "Addition" Type;
    PreludeSubtraction: "prelude" "Subtraction" Type;
    PreludeMultiplication: "prelude" "Multiplication" Type;
    PreludeDivision: "prelude" "Division" Type;
    PreludeRemainder: "prelude" "Remainder" Type;
    ///
    /// The instances the table gives, one for each number and trait.
    PreludeNatOrder: "prelude" "nat_order" Global;
    PreludeNatAddition: "prelude" "nat_addition" Global;
    PreludeNatSubtraction: "prelude" "nat_subtraction" Global;
    PreludeNatMultiplication: "prelude" "nat_multiplication" Global;
    PreludeNatDivision: "prelude" "nat_division" Global;
    PreludeNatRemainder: "prelude" "nat_remainder" Global;
    PreludeIntOrder: "prelude" "int_order" Global;
    PreludeIntAddition: "prelude" "int_addition" Global;
    PreludeIntSubtraction: "prelude" "int_subtraction" Global;
    PreludeIntMultiplication: "prelude" "int_multiplication" Global;
    PreludeIntDivision: "prelude" "int_division" Global;
    PreludeIntRemainder: "prelude" "int_remainder" Global;
    MemoryPartAddition: "memory" "part_addition" Global;
    MemoryPartMultiplication: "memory" "part_multiplication" Global;
    MachineU8Order: "machine" "u8_order" Global;
    MachineU8DecidableOrder: "machine" "u8_decidable_order" Global;
    MachineU8DecidableEquality: "machine" "u8_decidable_equality" Global;
    MachineU8Addition: "machine" "u8_addition" Global;
    MachineU8Subtraction: "machine" "u8_subtraction" Global;
    MachineU8Multiplication: "machine" "u8_multiplication" Global;
    MachineU8Division: "machine" "u8_division" Global;
    MachineU8Remainder: "machine" "u8_remainder" Global;
    MachineU16Order: "machine" "u16_order" Global;
    MachineU16DecidableOrder: "machine" "u16_decidable_order" Global;
    MachineU16DecidableEquality: "machine" "u16_decidable_equality" Global;
    MachineU16Addition: "machine" "u16_addition" Global;
    MachineU16Subtraction: "machine" "u16_subtraction" Global;
    MachineU16Multiplication: "machine" "u16_multiplication" Global;
    MachineU16Division: "machine" "u16_division" Global;
    MachineU16Remainder: "machine" "u16_remainder" Global;
    MachineU32Order: "machine" "u32_order" Global;
    MachineU32DecidableOrder: "machine" "u32_decidable_order" Global;
    MachineU32DecidableEquality: "machine" "u32_decidable_equality" Global;
    MachineU32Addition: "machine" "u32_addition" Global;
    MachineU32Subtraction: "machine" "u32_subtraction" Global;
    MachineU32Multiplication: "machine" "u32_multiplication" Global;
    MachineU32Division: "machine" "u32_division" Global;
    MachineU32Remainder: "machine" "u32_remainder" Global;
    MachineU64Order: "machine" "u64_order" Global;
    MachineU64DecidableOrder: "machine" "u64_decidable_order" Global;
    MachineU64DecidableEquality: "machine" "u64_decidable_equality" Global;
    MachineU64Addition: "machine" "u64_addition" Global;
    MachineU64Subtraction: "machine" "u64_subtraction" Global;
    MachineU64Multiplication: "machine" "u64_multiplication" Global;
    MachineU64Division: "machine" "u64_division" Global;
    MachineU64Remainder: "machine" "u64_remainder" Global;
    MachineI8Order: "machine" "i8_order" Global;
    MachineI8DecidableOrder: "machine" "i8_decidable_order" Global;
    MachineI8DecidableEquality: "machine" "i8_decidable_equality" Global;
    MachineI8Addition: "machine" "i8_addition" Global;
    MachineI8Subtraction: "machine" "i8_subtraction" Global;
    MachineI8Multiplication: "machine" "i8_multiplication" Global;
    MachineI8Division: "machine" "i8_division" Global;
    MachineI8Remainder: "machine" "i8_remainder" Global;
    MachineI16Order: "machine" "i16_order" Global;
    MachineI16DecidableOrder: "machine" "i16_decidable_order" Global;
    MachineI16DecidableEquality: "machine" "i16_decidable_equality" Global;
    MachineI16Addition: "machine" "i16_addition" Global;
    MachineI16Subtraction: "machine" "i16_subtraction" Global;
    MachineI16Multiplication: "machine" "i16_multiplication" Global;
    MachineI16Division: "machine" "i16_division" Global;
    MachineI16Remainder: "machine" "i16_remainder" Global;
    MachineI32Order: "machine" "i32_order" Global;
    MachineI32DecidableOrder: "machine" "i32_decidable_order" Global;
    MachineI32DecidableEquality: "machine" "i32_decidable_equality" Global;
    MachineI32Addition: "machine" "i32_addition" Global;
    MachineI32Subtraction: "machine" "i32_subtraction" Global;
    MachineI32Multiplication: "machine" "i32_multiplication" Global;
    MachineI32Division: "machine" "i32_division" Global;
    MachineI32Remainder: "machine" "i32_remainder" Global;
    MachineI64Order: "machine" "i64_order" Global;
    MachineI64DecidableOrder: "machine" "i64_decidable_order" Global;
    MachineI64DecidableEquality: "machine" "i64_decidable_equality" Global;
    MachineI64Addition: "machine" "i64_addition" Global;
    MachineI64Subtraction: "machine" "i64_subtraction" Global;
    MachineI64Multiplication: "machine" "i64_multiplication" Global;
    MachineI64Division: "machine" "i64_division" Global;
    MachineI64Remainder: "machine" "i64_remainder" Global;
    FloatsF32Addition: "floats" "f32_addition" Global;
    FloatsF32Subtraction: "floats" "f32_subtraction" Global;
    FloatsF32Multiplication: "floats" "f32_multiplication" Global;
    FloatsF32Division: "floats" "f32_division" Global;
    FloatsF64Addition: "floats" "f64_addition" Global;
    FloatsF64Subtraction: "floats" "f64_subtraction" Global;
    FloatsF64Multiplication: "floats" "f64_multiplication" Global;
    FloatsF64Division: "floats" "f64_division" Global;
}

impl Known {
    /// How many names the table has.
    pub const COUNT: usize = Known::ALL.len();

    /// The constructors of `Width` of `machine.lus`, in the order of
    /// [`Width::ALL`](crate::integer::Width::ALL).
    pub const WIDTHS: [Known; 4] = [
        Known::MachineWidthCtorW8,
        Known::MachineWidthCtorW16,
        Known::MachineWidthCtorW32,
        Known::MachineWidthCtorW64,
    ];

    /// The externs of the operators of `lang.md` 2.12, in the order of the
    /// operators of [`Operation::ALL`](crate::integer::Operation::ALL).
    pub const OPERATIONS: [Known; 14] = [
        Known::MachineAddExact,
        Known::MachineSubExact,
        Known::MachineMulExact,
        Known::MachineDivExact,
        Known::MachineRemExact,
        Known::MachineAnd,
        Known::MachineOr,
        Known::MachineXor,
        Known::MachineShl,
        Known::MachineShr,
        Known::MachineLt,
        Known::MachineLe,
        Known::MachineEq,
        Known::MachineNe,
    ];

    /// The wrapping externs of `lang.md` 2.11: `wrapping_sum`, `wrapping_difference` and
    /// `wrapping_product`.
    pub const WRAPPING: [Known; 3] = [
        Known::MachineAddWrap,
        Known::MachineSubWrap,
        Known::MachineMulWrap,
    ];

    /// The operations of `lang.md` 2.11 that a program calls by name and
    /// that are none of the forms above, in the order of
    /// [`Named::ALL`](crate::integer::Named::ALL).
    pub const NAMED: [Known; 13] = [
        Known::MachineNot,
        Known::MachinePopcount,
        Known::MachineClz,
        Known::MachineCtz,
        Known::MachineBswap,
        Known::MachineBitreverse,
        Known::MachineMin,
        Known::MachineMax,
        Known::MachineRotateLeft,
        Known::MachineRotateRight,
        Known::MachineMulWide,
        Known::MachineAddCarry,
        Known::MachineSubBorrow,
    ];

    /// The constructors of `Precision` of `floats.lus`, in the order of
    /// [`Precision::ALL`](crate::float::Precision::ALL).
    pub const PRECISIONS: [Known; 2] = [
        Known::FloatsPrecisionCtorSingle,
        Known::FloatsPrecisionCtorDouble,
    ];

    /// The operations of `floats.lus` that run, in the order of
    /// [`FloatOp::ALL`](crate::float::FloatOp::ALL).
    pub const FLOATS: [Known; 23] = [
        Known::FloatsToBits,
        Known::FloatsFromBits,
        Known::FloatsNegate,
        Known::FloatsAbs,
        Known::FloatsCopysign,
        Known::FloatsIsNegative,
        Known::FloatsIsNan,
        Known::FloatsIsInfinite,
        Known::FloatsIsZero,
        Known::FloatsIsSubnormal,
        Known::FloatsLess,
        Known::FloatsLessEqual,
        Known::FloatsEqual,
        Known::FloatsNotEqual,
        Known::FloatsToInteger,
        Known::FloatsFromInteger,
        Known::FloatsSum,
        Known::FloatsDifference,
        Known::FloatsProduct,
        Known::FloatsQuotient,
        Known::FloatsSquareRoot,
        Known::FloatsFusedMultiplyAdd,
        Known::FloatsToPrecision,
    ];

    /// The constructors of `Lanes` of `simd.lus`, from `X2` to `X64`.
    pub const LANES: [Known; 6] = [
        Known::SimdLanesCtorX2,
        Known::SimdLanesCtorX4,
        Known::SimdLanesCtorX8,
        Known::SimdLanesCtorX16,
        Known::SimdLanesCtorX32,
        Known::SimdLanesCtorX64,
    ];

    /// The operations of `simd.lus` that run, each one instruction or
    /// intrinsic of LLVM on a vector type.
    pub const SIMD: [Known; 35] = [
        Known::SimdSplat,
        Known::SimdExtract,
        Known::SimdInsert,
        Known::SimdShuffle,
        Known::SimdAddWrap,
        Known::SimdSubWrap,
        Known::SimdMulWrap,
        Known::SimdMin,
        Known::SimdMax,
        Known::SimdAnd,
        Known::SimdOr,
        Known::SimdXor,
        Known::SimdNot,
        Known::SimdShl,
        Known::SimdShr,
        Known::SimdRotateLeft,
        Known::SimdRotateRight,
        Known::SimdPopcount,
        Known::SimdClz,
        Known::SimdCtz,
        Known::SimdBswap,
        Known::SimdBitreverse,
        Known::SimdLt,
        Known::SimdEq,
        Known::SimdSelect,
        Known::SimdReduceAdd,
        Known::SimdReduceAnd,
        Known::SimdReduceOr,
        Known::SimdReduceXor,
        Known::SimdReduceMin,
        Known::SimdReduceMax,
        Known::SimdLoadLanes,
        Known::SimdLoadLanesAligned,
        Known::SimdStoreLanes,
        Known::SimdStoreLanesAligned,
    ];

    /// The checked externs of `lang.md` 2.11, `checked_sum` to
    /// `checked_shift_right`.
    pub const CHECKED: [Known; 7] = [
        Known::MachineAddChecked,
        Known::MachineSubChecked,
        Known::MachineMulChecked,
        Known::MachineDivChecked,
        Known::MachineRemChecked,
        Known::MachineShlChecked,
        Known::MachineShrChecked,
    ];

    /// The conversions of `lang.md` 2.11: `convert`, `checked_convert` and
    /// `wrapping_convert`.
    pub const CONVERSIONS: [Known; 3] = [
        Known::MachineConvert,
        Known::MachineConvertChecked,
        Known::MachineConvertWrap,
    ];

    /// The atomic instructions of `lang.md` 4.10 over a `Cell` and a
    /// `RiseCell`, and the fence: each takes an order.
    pub const INSTRUCTIONS: [Known; 7] = [
        Known::AtomicLoad,
        Known::AtomicStore,
        Known::AtomicCompareExchange,
        Known::AtomicRmw,
        Known::AtomicFence,
        Known::AtomicRiseLoad,
        Known::AtomicRiseStore,
    ];

    /// The sequential atomic instructions of `lang.md` 4.10, in the order of
    /// [`Known::INSTRUCTIONS`].
    pub const SEQUENTIAL_INSTRUCTIONS: [Known; 4] = [
        Known::AtomicSeqLoad,
        Known::AtomicSeqStore,
        Known::AtomicSeqCompareExchange,
        Known::AtomicSeqRmw,
    ];

    /// The constructors of `Layout` of the prelude (`lang.md` 3.5).
    pub const LAYOUTS: [Known; 12] = [
        Known::PreludeLayoutCtorScalar,
        Known::PreludeLayoutCtorArray,
        Known::PreludeLayoutCtorUnaligned,
        Known::PreludeLayoutCtorRecord,
        Known::PreludeLayoutCtorField,
        Known::PreludeLayoutCtorErased,
        Known::PreludeLayoutCtorEnd,
        Known::PreludeLayoutCtorTagged,
        Known::PreludeLayoutCtorUntagged,
        Known::PreludeLayoutCtorChoice,
        Known::PreludeLayoutCtorLast,
        Known::PreludeLayoutCtorNiche,
    ];

    /// The constructors of `Scalar` of the prelude (`lang.md` 3.5).
    pub const SCALARS: [Known; 4] = [
        Known::PreludeScalarCtorNumber,
        Known::PreludeScalarCtorByte,
        Known::PreludeScalarCtorAddress,
        Known::PreludeScalarCtorCode,
    ];

    /// The lemmas of the prelude that the proofs of `Filled` are made of
    /// (`lang.md` 3.1).
    pub const FILLED_STEPS: [Known; 10] = [
        Known::PreludeFilledNoArray,
        Known::PreludeSolidNoArray,
        Known::PreludeFilledCons,
        Known::PreludeFilledAppend,
        Known::PreludeFilledContents,
        Known::PreludeFilledReplicate,
        Known::PreludeFilledTake,
        Known::PreludeFilledDrop,
        Known::PreludeFilledUpdate,
        Known::PreludeHasArray,
    ];

    /// The constructors of `Option` of the prelude, `None` and `Some`.
    pub const OPTIONS: [Known; 2] = [Known::PreludeOptionCtorNone, Known::PreludeOptionCtorSome];

    /// The constructors of `Result` of the prelude, `Ok` and `Error`.
    pub const RESULTS: [Known; 2] = [Known::PreludeResultCtorOk, Known::PreludeResultCtorError];

    /// The names of `bytes.lus` that the proofs of `Valid` are made of
    /// (`lang.md` 3.5).
    pub const VALID_STEPS: [Known; 14] = [
        Known::BytesFromNumbers,
        Known::BytesAddressAs,
        Known::BytesReadNumbers,
        Known::BytesReadNumbersAt,
        Known::BytesReadAddress,
        Known::BytesBoundedAs,
        Known::BytesBoundedSmaller,
        Known::BytesBounded,
        Known::BytesBoundedScalar,
        Known::BytesBytesLen,
        Known::BytesReadsToBytes,
        Known::BytesNumberAt,
        Known::BytesReadNumberAt,
        Known::BytesExactToBytes,
    ];
}

impl Known {
    /// The name of the table that `module.name` is, for a global or a type
    /// of the library: `module` is the path of the file under the root
    /// `std`. A constructor is found through its type, by
    /// [`Known::ctors_of`].
    ///
    /// # Cost
    ///
    /// The first call builds a map of every name of the table that is not a
    /// constructor, by `(module, name)`, once for the whole run: linear in
    /// [`Known::COUNT`] times the logarithm of it. Every call after it is one lookup
    /// in that map, logarithmic in the table.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_builtin`.
    pub fn of(module: &str, name: &str) -> Option<Known> {
        static BY_NAME: OnceLock<BTreeMap<(&'static str, &'static str), Known>> = OnceLock::new();
        let by_name = BY_NAME.get_or_init(|| {
            Known::ALL
                .iter()
                .filter(|known| !matches!(known.kind(), Kind::Ctor(_)))
                .map(|known| ((known.module(), known.name()), *known))
                .collect()
        });
        by_name.get(&(module, name)).copied()
    }

    /// The constructors of the table of the type `self`.
    ///
    /// # Cost
    ///
    /// A lazy iterator over the whole table: consuming it reads every name of
    /// [`Known::ALL`] and calls [`Known::kind`] on each, so linear in
    /// [`Known::COUNT`], whatever the number of constructors the type has.
    pub fn ctors_of(self) -> impl Iterator<Item = Known> {
        Known::ALL
            .iter()
            .copied()
            .filter(move |known| known.kind() == Kind::Ctor(self))
    }

    /// The answer of `Objective` for a declared type of the library that it
    /// answers by name and not by its class (`lang.md` 3.8): a token that
    /// every thread holds as it is, or a fact that says what its thread has
    /// seen.
    ///
    /// # Cost
    ///
    /// Constant time: one match on the name.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::objective::by_name` checks this again: the declared types
    /// of the library that Objective answers by name (`lang.md` 3.8).
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_known`.
    pub fn objective(self) -> Option<bool> {
        match self {
            Known::InvariantInvariant
            | Known::InvariantPermanent
            | Known::InvariantStake
            | Known::GhostOwn
            | Known::MemoryAlloc
            | Known::AtomicCell
            | Known::AtomicSeqCell
            | Known::AtomicRiseCell
            | Known::AtomicWrote
            | Known::ProphecyProphecy
            | Known::ThreadsThread => Some(true),
            Known::MemoryAccess
            | Known::MemoryFrozen
            | Known::InvariantMask
            | Known::AtomicIn
            | Known::AtomicSeen
            | Known::AtomicTurn
            | Known::AtomicAcquires
            | Known::AtomicReleases => Some(false),
            _ => None,
        }
    }

    /// True for a declared fact of the library that speaks of a token that
    /// is gone or shared, which the search reads (`lang.md` 4.6).
    ///
    /// # Cost
    ///
    /// Constant time: one match on the name.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_known`.
    pub fn is_read_fact(self) -> bool {
        matches!(
            self,
            Known::MemoryFrozen
                | Known::InvariantInvariant
                | Known::InvariantPermanent
                | Known::MemoryExposed
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signature::Builtins;

    /// What the library declares for the name at `at`, of its kind.
    fn found_at(at: usize, known: Known) -> Found {
        let id = u32::try_from(at).unwrap_or(u32::MAX);
        match known.kind() {
            Kind::Global => Found::Global(GlobalId::new(id)),
            Kind::Type => Found::Type(TypeConId::new(id)),
            Kind::Ctor(_) => Found::Ctor(CtorId::new(id)),
        }
    }

    #[test]
    fn a_name_reads_what_was_set_for_it_alone() {
        let mut builtins = Builtins::default();
        for (at, known) in Known::ALL.iter().enumerate() {
            builtins.set(*known, found_at(at, *known));
        }
        builtins.clear(Known::PreludeNat);
        for (at, known) in Known::ALL.iter().enumerate() {
            let wanted = (*known != Known::PreludeNat).then(|| found_at(at, *known));
            assert_eq!(builtins.found(*known), wanted, "{known:?}");
        }
    }

    /// A group is read by `globals` or by `ctors`, which see only names of
    /// that kind.
    #[test]
    fn a_group_holds_names_of_one_kind() {
        let groups: [&[Known]; 18] = [
            &Known::WIDTHS,
            &Known::PRECISIONS,
            &Known::FLOATS,
            &Known::LANES,
            &Known::SIMD,
            &Known::OPERATIONS,
            &Known::WRAPPING,
            &Known::NAMED,
            &Known::CHECKED,
            &Known::CONVERSIONS,
            &Known::INSTRUCTIONS,
            &Known::SEQUENTIAL_INSTRUCTIONS,
            &Known::LAYOUTS,
            &Known::SCALARS,
            &Known::FILLED_STEPS,
            &Known::OPTIONS,
            &Known::RESULTS,
            &Known::VALID_STEPS,
        ];
        for group in groups {
            let ctor = |known: &Known| matches!(known.kind(), Kind::Ctor(_));
            let globals = group.iter().all(|known| known.kind() == Kind::Global);
            assert!(globals || group.iter().all(ctor), "{group:?}");
        }
    }

    #[test]
    fn a_name_is_in_the_table_once() {
        let mut seen = std::collections::BTreeSet::new();
        for known in Known::ALL {
            let key = match known.kind() {
                Kind::Ctor(of) => (known.module(), of.name(), known.name()),
                _ => (known.module(), "", known.name()),
            };
            assert!(seen.insert(key), "{known:?} is twice in the table");
        }
    }

    #[test]
    fn a_constructor_is_of_a_type_of_its_file() {
        for known in Known::ALL {
            if let Kind::Ctor(of) = known.kind() {
                assert_eq!(of.kind(), Kind::Type, "{known:?}");
                assert_eq!(of.module(), known.module(), "{known:?}");
            }
        }
    }

    #[test]
    fn a_name_is_found_by_its_file_and_its_name() {
        assert_eq!(Known::of("memory", "deallocate"), Some(Known::MemoryFree));
        assert_eq!(Known::of("memory", "Alloc"), Some(Known::MemoryAlloc));
        assert_eq!(
            Known::of("memory", "allocate"),
            Some(Known::MemoryAllocFunction)
        );
        assert_eq!(Known::of("app.memory", "deallocate"), None);
        assert_eq!(Known::of("prelude", "Zero"), None);
        let nat: Vec<Known> = Known::PreludeNat.ctors_of().collect();
        assert_eq!(nat, [Known::PreludeNatCtorZero, Known::PreludeNatCtorSucc]);
    }
}
