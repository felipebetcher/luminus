//! The names of `std/` the compiler knows, in one table: the file under the
//! root `std`, the name, what the name is, and the field of [`Builtins`] it
//! fills when it has one (`lang.md` 2.9 and 2.11).
//!
//! The elaborator finds each name as the library declares it and says so to
//! the signature by its [`Known`] id. Every other pass reads the id, through
//! [`Builtins`] or [`Signature::known_global`](crate::signature::Signature),
//! and never the name: a file of a program named like a file of the library
//! is not the library, since it is not under the root `std`.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use crate::ids::{CtorId, GlobalId, TypeConId};
use crate::signature::Builtins;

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

/// The table. Each line is the id, the file under the root `std`, the name,
/// its kind, and the field of [`Builtins`] it fills, when it fills one. A
/// name with no field is read by its id alone, by the backend's table of
/// externs or by one of the columns below.
macro_rules! table {
    ($(
        $known:ident: $module:literal $name:literal $kind:ident $(($of:ident))?
            $(=> $field:ident $([$slot:literal])?)?;
    )*) => {
        /// A name of `std/` the compiler knows.
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub enum Known {
            $(
                #[doc = concat!("`", $name, "` of `", $module, ".lus`.")]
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

        /// Sets the field of `Builtins` that `known` fills, if it fills one
        /// and `found` is of its kind.
        pub(crate) fn fill(builtins: &mut Builtins, known: Known, found: Found) {
            match (known, found) {
                $($(
                    (Known::$known, Found::$kind(id)) => {
                        builtins.$field $([$slot])? = Some(id);
                    }
                )?)*
                _ => {}
            }
        }

        /// Empties the field of `Builtins` that `known` fills, if it fills one.
        pub(crate) fn clear(builtins: &mut Builtins, known: Known) {
            match known {
                $($(
                    Known::$known => builtins.$field $([$slot])? = None,
                )?)*
                #[allow(unreachable_patterns)]
                _ => {}
            }
        }

        /// What the field of `Builtins` that `known` fills holds, as what the
        /// library declared. `None` for a name that fills no field.
        pub(crate) fn read(builtins: &Builtins, known: Known) -> Option<Found> {
            match known {
                $($(
                    Known::$known => builtins.$field $([$slot])?.map(Found::$kind),
                )?)*
                #[allow(unreachable_patterns)]
                _ => None,
            }
        }
    };
}

table! {
    // `prelude.lus`
    PreludeObjective: "prelude" "Objective" Global => objective;
    PreludeNoMask: "prelude" "NoMask" Global => no_mask;
    PreludeDepth: "prelude" "depth" Global => depth;
    PreludeNat: "prelude" "Nat" Type => nat;
    PreludeArrayLen: "prelude" "array_len" Global => array_len;
    PreludeAdd: "prelude" "add" Global => add;
    PreludeSub: "prelude" "sub" Global => sub;
    PreludeHalf: "prelude" "half" Global => half;
    PreludePow2: "prelude" "pow2" Global => pow2;
    PreludeMul: "prelude" "mul" Global => mul;
    PreludeDiv: "prelude" "div" Global => div;
    PreludeRem: "prelude" "rem" Global => rem;
    PreludeBitwise: "prelude" "bitwise" Global => bitwise;
    PreludeIntDiff: "prelude" "int_diff" Global => int_diff;
    PreludeLe: "prelude" "Le" Type => le;
    PreludeLt: "prelude" "Lt" Global => lt;
    PreludeEq: "prelude" "Eq" Type => eq;
    PreludeSym: "prelude" "sym" Global => sym;
    PreludeTrans: "prelude" "trans" Global => trans;
    PreludeCong: "prelude" "cong" Global => cong;
    PreludeCast: "prelude" "cast" Global => cast;
    PreludeCongWith: "prelude" "cong_with" Global => cong_with;
    PreludeCastWith: "prelude" "cast_with" Global => cast_with;
    PreludeNot: "prelude" "Not" Global => not;
    PreludeEmpty: "prelude" "Empty" Type => empty;
    PreludeLex: "prelude" "Lex" Type => lex;
    PreludeNoSize: "prelude" "NoSize" Global => no_size;
    PreludeFilled: "prelude" "Filled" Global => filled;
    PreludeAcc: "prelude" "Acc" Type => acc_type;
    PreludeWfNat: "prelude" "wf_nat" Global => wf_nat;
    PreludeInt: "prelude" "Int" Type => int;
    PreludeIntNeg: "prelude" "int_neg" Global => int_neg;
    PreludeIntAdd: "prelude" "int_add" Global => int_add;
    PreludeIntSub: "prelude" "int_sub" Global => int_sub;
    PreludeIntMul: "prelude" "int_mul" Global => int_mul;
    PreludeIntDiv: "prelude" "int_div" Global => int_div;
    PreludeIntRem: "prelude" "int_rem" Global => int_rem;
    PreludeIntFloor: "prelude" "int_floor" Global => int_floor;
    PreludeIntMod: "prelude" "int_mod" Global => int_mod;
    PreludeIntLe: "prelude" "IntLe" Global => int_le;
    PreludeIntLt: "prelude" "IntLt" Global => int_lt;
    PreludeUnit: "prelude" "Unit" Type => unit;
    PreludeOption: "prelude" "Option" Type;
    PreludeResult: "prelude" "Result" Type;
    PreludeFull: "prelude" "Full" Type => full;
    PreludeSplits: "prelude" "Splits" Global => splits;
    PreludeArray: "prelude" "Array" Global => array;
    PreludeContent: "prelude" "Content" Type => content;
    PreludeContents: "prelude" "contents" Global => contents;
    PreludeList: "prelude" "List" Type => list;
    PreludeContentAt: "prelude" "content_at" Global => content_at;
    PreludeUpdate: "prelude" "update" Global => update;
    PreludeTake: "prelude" "take" Global => take;
    PreludeDrop: "prelude" "drop" Global => drop;
    PreludeAppend: "prelude" "append" Global => append;
    PreludeReplicate: "prelude" "replicate" Global => replicate;
    PreludeSetNth: "prelude" "set_nth" Global => set_nth;
    PreludeLength: "prelude" "length" Global => length;
    PreludeEqNat: "prelude" "eq_nat" Global => eq_nat;
    PreludeContentAtUpdateSame: "prelude" "content_at_update_same" Global => content_at_update_same;
    PreludeContentAtUpdateOther: "prelude" "content_at_update_other" Global => content_at_update_other;
    PreludeContentAtAppendLeft: "prelude" "content_at_append_left" Global => content_at_append_left;
    PreludeContentAtAppendRight: "prelude" "content_at_append_right" Global => content_at_append_right;
    PreludeContentAtReplicate: "prelude" "content_at_replicate" Global => content_at_replicate;
    PreludeContentAtContents: "prelude" "content_at_contents" Global => content_at_contents;
    PreludeContentAtTake: "prelude" "content_at_take" Global => content_at_take;
    PreludeTakeOne: "prelude" "take_one" Global => take_one;
    PreludeDropOne: "prelude" "drop_one" Global => drop_one;
    PreludeAppendTakeDrop: "prelude" "append_take_drop" Global => append_take_drop;
    PreludeMendCell: "prelude" "mend_cell" Global => mend_cell;
    PreludeMendUpdate: "prelude" "mend_update" Global => mend_update;
    PreludeMendUpdateAfter: "prelude" "mend_update_after" Global => mend_update_after;
    PreludeArrayEq: "prelude" "array_eq" Global => array_eq;
    PreludeDropDrop: "prelude" "drop_drop" Global => drop_drop;
    PreludeMendRange: "prelude" "mend_range" Global => pieces_of_range;
    PreludeContentAtDrop: "prelude" "content_at_drop" Global => content_at_drop;
    PreludeLengthUpdate: "prelude" "length_update" Global => length_update;
    PreludeLengthAppend: "prelude" "length_append" Global => length_append;
    PreludeLengthTake: "prelude" "length_take" Global => length_take;
    PreludeLengthTakeAny: "prelude" "length_take_any" Global => length_take_any;
    PreludeLengthDrop: "prelude" "length_drop" Global => length_drop;
    PreludeLengthContents: "prelude" "length_contents" Global => length_contents;
    PreludeLengthReplicate: "prelude" "length_replicate" Global => length_replicate;
    PreludeLengthSetNth: "prelude" "length_set_nth" Global => length_set_nth;
    PreludeSetNthAppend: "prelude" "set_nth_append" Global => set_nth_append;
    PreludeBool: "prelude" "Bool" Type;
    PreludeScalar: "prelude" "Scalar" Type;
    PreludeLayout: "prelude" "Layout" Type => layout_type;
    PreludeLayoutOf: "prelude" "layout" Global => layout;
    PreludeRep: "prelude" "rep" Global => rep;
    PreludeRepOf: "prelude" "Rep" Global => rep_type;
    PreludeRepCells: "prelude" "rep_cells" Global => rep_cells;
    PreludeByte: "prelude" "Byte" Global => byte;
    PreludeHeld: "prelude" "held" Global => held;
    PreludeFilledNoArray: "prelude" "filled_no_array" Global => filled_steps[0];
    PreludeSolidNoArray: "prelude" "solid_no_array" Global => filled_steps[1];
    PreludeFilledCons: "prelude" "filled_cons" Global => filled_steps[2];
    PreludeFilledAppend: "prelude" "filled_append" Global => filled_steps[3];
    PreludeFilledContents: "prelude" "filled_contents" Global => filled_steps[4];
    PreludeFilledReplicate: "prelude" "filled_replicate" Global => filled_steps[5];
    PreludeFilledTake: "prelude" "filled_take" Global => filled_steps[6];
    PreludeFilledDrop: "prelude" "filled_drop" Global => filled_steps[7];
    PreludeFilledUpdate: "prelude" "filled_update" Global => filled_steps[8];
    PreludeHasArray: "prelude" "has_array" Global => filled_steps[9];
    PreludeFilledAt: "prelude" "filled_at" Global => filled_at;
    PreludeNth: "prelude" "nth" Global => nth;
    PreludeFilledNth: "prelude" "filled_nth" Global => filled_nth;
    PreludeFullParts: "prelude" "full_parts" Global => full_parts;
    PreludeNatCtorZero: "prelude" "Zero" Ctor(PreludeNat) => zero;
    PreludeNatCtorSucc: "prelude" "Succ" Ctor(PreludeNat) => succ;
    PreludeAccCtorAcc: "prelude" "Acc" Ctor(PreludeAcc) => acc;
    PreludeContentCtorUninit: "prelude" "Uninit" Ctor(PreludeContent) => uninit;
    PreludeContentCtorInit: "prelude" "Init" Ctor(PreludeContent) => init;
    PreludeListCtorNil: "prelude" "Nil" Ctor(PreludeList) => nil;
    PreludeListCtorCons: "prelude" "Cons" Ctor(PreludeList) => cons;
    PreludeFullCtorFull: "prelude" "Full" Ctor(PreludeFull) => full_of;
    PreludeIntCtorNonNeg: "prelude" "NonNeg" Ctor(PreludeInt) => non_neg;
    PreludeIntCtorNeg: "prelude" "Neg" Ctor(PreludeInt) => neg;
    PreludeUnitCtorUnit: "prelude" "Unit" Ctor(PreludeUnit) => unit_value;
    PreludeOptionCtorNone: "prelude" "None" Ctor(PreludeOption) => options[0];
    PreludeOptionCtorSome: "prelude" "Some" Ctor(PreludeOption) => options[1];
    PreludeResultCtorOk: "prelude" "Ok" Ctor(PreludeResult) => results[0];
    PreludeResultCtorError: "prelude" "Error" Ctor(PreludeResult) => results[1];
    PreludeBoolCtorYes: "prelude" "Yes" Ctor(PreludeBool) => yes;
    PreludeBoolCtorNo: "prelude" "No" Ctor(PreludeBool) => no;
    PreludeScalarCtorNumber: "prelude" "Number" Ctor(PreludeScalar) => scalars[0];
    PreludeScalarCtorByte: "prelude" "Byte" Ctor(PreludeScalar) => scalars[1];
    PreludeScalarCtorAddress: "prelude" "Address" Ctor(PreludeScalar) => scalars[2];
    PreludeScalarCtorCode: "prelude" "Code" Ctor(PreludeScalar) => scalars[3];
    PreludeLayoutCtorScalar: "prelude" "Scalar" Ctor(PreludeLayout) => layouts[0];
    PreludeLayoutCtorArray: "prelude" "Array" Ctor(PreludeLayout) => layouts[1];
    PreludeLayoutCtorUnaligned: "prelude" "Unaligned" Ctor(PreludeLayout) => layouts[2];
    PreludeLayoutCtorRecord: "prelude" "Record" Ctor(PreludeLayout) => layouts[3];
    PreludeLayoutCtorField: "prelude" "Field" Ctor(PreludeLayout) => layouts[4];
    PreludeLayoutCtorErased: "prelude" "Erased" Ctor(PreludeLayout) => layouts[5];
    PreludeLayoutCtorEnd: "prelude" "End" Ctor(PreludeLayout) => layouts[6];
    PreludeLayoutCtorTagged: "prelude" "Tagged" Ctor(PreludeLayout) => layouts[7];
    PreludeLayoutCtorUntagged: "prelude" "Untagged" Ctor(PreludeLayout) => layouts[8];
    PreludeLayoutCtorChoice: "prelude" "Choice" Ctor(PreludeLayout) => layouts[9];
    PreludeLayoutCtorLast: "prelude" "Last" Ctor(PreludeLayout) => layouts[10];
    PreludeLayoutCtorOneWord: "prelude" "OneWord" Ctor(PreludeLayout) => layouts[11];
    PreludeLexCtorFirst: "prelude" "LexFirst" Ctor(PreludeLex) => lex_first;
    PreludeLexCtorSecond: "prelude" "LexSecond" Ctor(PreludeLex) => lex_second;
    // `machine.lus`
    MachineInteger: "machine" "Integer" Global => integer;
    MachineSign: "machine" "Sign" Type => sign;
    MachineWidth: "machine" "Width" Type => width;
    MachineNat: "machine" "nat" Global => nat_of;
    MachineNatInj: "machine" "nat_inj" Global => nat_inj;
    MachineIntInj: "machine" "int_inj" Global => int_inj;
    MachineInt: "machine" "int" Global => int_of;
    MachineNatOp: "machine" "nat_op" Global => nat_op;
    MachineIntOp: "machine" "int_op" Global => int_op;
    MachineAddWrap: "machine" "add_wrap" Global => wrapping[0];
    MachineSubWrap: "machine" "sub_wrap" Global => wrapping[1];
    MachineMulWrap: "machine" "mul_wrap" Global => wrapping[2];
    MachineAddChecked: "machine" "add_checked" Global => checked[0];
    MachineSubChecked: "machine" "sub_checked" Global => checked[1];
    MachineMulChecked: "machine" "mul_checked" Global => checked[2];
    MachineDivChecked: "machine" "div_checked" Global => checked[3];
    MachineRemChecked: "machine" "rem_checked" Global => checked[4];
    MachineShlChecked: "machine" "shl_checked" Global => checked[5];
    MachineShrChecked: "machine" "shr_checked" Global => checked[6];
    MachineConvert: "machine" "convert" Global => conversions[0];
    MachineConvertChecked: "machine" "convert_checked" Global => conversions[1];
    MachineConvertWrap: "machine" "convert_wrap" Global => conversions[2];
    MachineAddExact: "machine" "add_exact" Global => operations[0];
    MachineSubExact: "machine" "sub_exact" Global => operations[1];
    MachineMulExact: "machine" "mul_exact" Global => operations[2];
    MachineDivExact: "machine" "div_exact" Global => operations[3];
    MachineRemExact: "machine" "rem_exact" Global => operations[4];
    MachineAnd: "machine" "and" Global => operations[5];
    MachineOr: "machine" "or" Global => operations[6];
    MachineXor: "machine" "xor" Global => operations[7];
    MachineShl: "machine" "shl" Global => operations[8];
    MachineShr: "machine" "shr" Global => operations[9];
    MachineLt: "machine" "lt" Global => operations[10];
    MachineEq: "machine" "eq" Global => operations[11];
    MachineSignCtorUnsigned: "machine" "Unsigned" Ctor(MachineSign) => unsigned;
    MachineSignCtorSigned: "machine" "Signed" Ctor(MachineSign) => signed;
    MachineWidthCtorW8: "machine" "W8" Ctor(MachineWidth) => widths[0];
    MachineWidthCtorW16: "machine" "W16" Ctor(MachineWidth) => widths[1];
    MachineWidthCtorW32: "machine" "W32" Ctor(MachineWidth) => widths[2];
    MachineWidthCtorW64: "machine" "W64" Ctor(MachineWidth) => widths[3];
    // `memory.lus`
    MemoryStatic: "memory" "static" Global => static_cell;
    MemoryCheckerHeap: "memory" "checker_heap" Global => checker_heap;
    MemoryCloseCheckerHeap: "memory" "close_checker_heap" Global => close_checker_heap;
    MemoryEqRef: "memory" "eq_ref" Global => eq_ref;
    MemoryPart: "memory" "Part" Type => part;
    MemoryPartCtorWhole: "memory" "Whole" Ctor(MemoryPart) => part_whole;
    MemoryPartCtorFrac: "memory" "Frac" Ctor(MemoryPart) => part_frac;
    MemoryAbove: "memory" "Above" Type => above_type;
    MemoryAboveCtorLast: "memory" "Last" Ctor(MemoryAbove) => above_last;
    MemoryAboveCtorMore: "memory" "More" Ctor(MemoryAbove) => above_more;
    MemoryPartSum: "memory" "part_sum" Global => part_sum;
    MemoryPartHalf: "memory" "part_half" Global => part_half;
    MemoryPartOf: "memory" "part_of" Global => part_of;
    MemoryPartLe: "memory" "PartLe" Global => part_le;
    MemoryPartLt: "memory" "PartLt" Global => part_lt;
    MemorySize: "memory" "size" Global => size;
    MemoryAddress: "memory" "address" Global => address;
    MemoryAlign: "memory" "align" Global => align;
    MemoryRef: "memory" "Ref" Global => ref_type;
    MemoryAccess: "memory" "Access" Global => access;
    MemoryAlloc: "memory" "Alloc" Global => alloc;
    MemoryFrozen: "memory" "Frozen" Global => frozen;
    MemoryShell: "memory" "Shell" Global => shell;
    MemoryRead: "memory" "read" Global => read;
    MemoryMoveOut: "memory" "move_out" Global => move_out;
    MemoryWrite: "memory" "write" Global => write;
    MemorySet: "memory" "set" Global => set;
    MemoryReadAt: "memory" "read_at" Global => read_at;
    MemoryMoveOutAt: "memory" "move_out_at" Global => move_out_at;
    MemoryWriteAt: "memory" "write_at" Global => write_at;
    MemorySetAt: "memory" "set_at" Global => set_at;
    MemoryAtCell: "memory" "at_cell" Global => at_cell;
    MemoryAtOffset: "memory" "at_offset" Global => at_offset;
    MemoryRetype: "memory" "retype" Global => retype;
    MemoryIndex: "memory" "index" Global => index;
    MemorySlice: "memory" "slice" Global => slice;
    MemoryAlloca: "memory" "alloca" Global => alloca;
    MemoryOffsetOfOffset: "memory" "offset_of_offset" Global => offset_of_offset;
    MemoryCellOfOffset: "memory" "cell_of_offset" Global => cell_of_offset;
    MemoryForget: "memory" "forget" Global => forget;
    MemoryForgetAt: "memory" "forget_at" Global => forget_at;
    MemorySpread: "memory" "spread" Global => spread;
    MemoryGather: "memory" "gather" Global => gather;
    MemorySplitPart: "memory" "split_part" Global => split_part;
    MemoryJoinPart: "memory" "join_part" Global => join_part;
    MemoryCut: "memory" "cut" Global => cut_range;
    MemoryMend: "memory" "mend" Global => mend_range;
    MemoryAsCell: "memory" "as_cell" Global => as_cell;
    MemoryAsArray: "memory" "as_array" Global => as_array;
    MemoryFreeze: "memory" "freeze" Global => freeze;
    MemoryThaw: "memory" "thaw" Global => thaw;
    MemorySplitAlloc: "memory" "split_alloc" Global => split_alloc;
    MemoryJoinAlloc: "memory" "join_alloc" Global => join_alloc;
    MemoryBounded: "memory" "bounded" Global => bounded;
    MemoryApart: "memory" "apart" Global => apart;
    MemoryApartRanges: "memory" "apart_ranges" Global => apart_ranges;
    MemoryAgree: "memory" "agree" Global => agree;
    MemoryBelowFrozen: "memory" "below_frozen" Global => below_frozen;
    MemoryPlaced: "memory" "placed" Global => placed;
    MemoryAllocFunction: "memory" "alloc" Global => allocate;
    MemoryAllocArray: "memory" "alloc_array" Global => allocate_array;
    MemoryResizeArray: "memory" "resize_array" Global => resize_array;
    MemoryFree: "memory" "free" Global => free;
    MemoryFreeArray: "memory" "free_array" Global => free_array;
    MemoryFreeLibc: "memory" "free_libc" Global;
    MemoryMoveArray: "memory" "move_array" Global => move_array;
    MemoryWithAddress: "memory" "with_address" Global;
    MemoryExpose: "memory" "expose" Global;
    MemoryFromExposed: "memory" "from_exposed" Global;
    MemoryExposed: "memory" "Exposed" Global;
    MemoryAligned: "memory" "Aligned" Global => aligned;
    // `bytes.lus`
    BytesUnaligned: "bytes" "Unaligned" Global => unaligned;
    BytesPack: "bytes" "pack" Global => pack;
    BytesBytesOf: "bytes" "bytes_of" Global => bytes_of;
    BytesValueAt: "bytes" "value_at" Global => value_at;
    BytesValueAtBytesOf: "bytes" "value_at_bytes_of" Global => value_at_bytes_of;
    BytesBytesOfValueAt: "bytes" "bytes_of_value_at" Global => bytes_of_value_at;
    BytesFromToBytes: "bytes" "from_to_bytes" Global => from_to_bytes;
    BytesAlignedBytes: "bytes" "aligned_bytes" Global => aligned_bytes;
    BytesValid: "bytes" "Valid" Type => valid;
    BytesValidCtorValid: "bytes" "Valid" Ctor(BytesValid) => valid_ctor;
    BytesAddressRep: "bytes" "address_rep" Global => address_rep;
    BytesLowByte: "bytes" "low_byte" Global => low_byte;
    BytesHeldBounded: "bytes" "held_bounded" Global => held_bounded;
    BytesFromNumbers: "bytes" "from_numbers" Global => valid_steps[0];
    BytesAddressAs: "bytes" "address_as" Global => valid_steps[1];
    BytesReadNumbers: "bytes" "read_numbers" Global => valid_steps[2];
    BytesReadNumbersAt: "bytes" "read_numbers_at" Global => valid_steps[3];
    BytesReadAddress: "bytes" "read_address" Global => valid_steps[4];
    BytesBoundedAs: "bytes" "bounded_as" Global => valid_steps[5];
    BytesBoundedSmaller: "bytes" "bounded_smaller" Global => valid_steps[6];
    BytesBounded: "bytes" "Bounded" Global => valid_steps[7];
    BytesBoundedScalar: "bytes" "BoundedScalar" Global => valid_steps[8];
    BytesBytesLen: "bytes" "bytes_len" Global => valid_steps[9];
    BytesReadsToBytes: "bytes" "reads_to_bytes" Global => valid_steps[10];
    BytesNumberAt: "bytes" "number_at" Global => valid_steps[11];
    BytesReadNumberAt: "bytes" "read_number_at" Global => valid_steps[12];
    BytesExactToBytes: "bytes" "exact_to_bytes" Global => valid_steps[13];
    BytesPlainArray: "bytes" "plain_array" Global => plain_array;
    BytesKept: "bytes" "Kept" Type => kept;
    BytesKeptAlone: "bytes" "Alone" Ctor(BytesKept) => kept_alone;
    BytesKeptExact: "bytes" "Exact" Ctor(BytesKept) => kept_exact;
    BytesNumbers: "bytes" "numbers" Global => numbers;
    BytesToBytes: "bytes" "to_bytes" Global => to_bytes;
    BytesContentBytes: "bytes" "content_bytes" Global => content_bytes;
    BytesNumber: "bytes" "number" Global => byte_number;
    BytesPiece: "bytes" "piece" Global => byte_piece;
    BytesIntegerBytes: "bytes" "integer_bytes" Global => integer_bytes;
    BytesAsBytes: "bytes" "as_bytes" Global => as_bytes;
    BytesAsFullBytes: "bytes" "as_full_bytes" Global => as_full_bytes;
    BytesAsValue: "bytes" "as_value" Global => as_value;
    BytesAsUninit: "bytes" "as_uninit" Global => as_uninit;
    BytesValue: "bytes" "value" Global;
    BytesUnpack: "bytes" "unpack" Global;
    BytesCopyBytes: "bytes" "copy_bytes" Global;
    BytesFreezeBytes: "bytes" "freeze_bytes" Global;
    // `effects.lus`
    EffectsStr: "effects" "Str" Global => str_type;
    EffectsHost: "effects" "Host" Global => host;
    EffectsPuts: "effects" "puts" Global;
    EffectsExit: "effects" "exit" Global;
    // `device.lus`
    DeviceDevice: "device" "Device" Global => device;
    DeviceSplitDevice: "device" "split_device" Global => split_device;
    DeviceJoinDevice: "device" "join_device" Global => join_device;
    DeviceCutDevice: "device" "cut_device" Global => cut_device;
    DeviceMendDevice: "device" "mend_device" Global => mend_device;
    DeviceAsCellDevice: "device" "as_cell_device" Global => as_cell_device;
    DeviceAsArrayDevice: "device" "as_array_device" Global => as_array_device;
    DeviceRead: "device" "read" Global;
    DeviceWrite: "device" "write" Global;
    // `threads.lus`
    ThreadsSpawn: "threads" "spawn" Global;
    ThreadsThread: "threads" "Thread" Global => thread;
    ThreadsJoin: "threads" "join" Global;
    // `invariant.lus`
    InvariantMask: "invariant" "Mask" Global => mask;
    InvariantRootMask: "invariant" "RootMask" Global => root_mask;
    InvariantAbove: "invariant" "Above" Global => above;
    InvariantFirst: "invariant" "first" Global => first;
    InvariantCreate: "invariant" "create" Global;
    InvariantInvariant: "invariant" "Invariant" Global => invariant;
    InvariantOpened: "invariant" "Opened" Global => opened;
    InvariantKind: "invariant" "Kind" Type => kind;
    InvariantStake: "invariant" "Stake" Global => stake;
    InvariantSplitStake: "invariant" "split_stake" Global => split_stake;
    InvariantJoinStake: "invariant" "join_stake" Global => join_stake;
    InvariantKindCtorAtomic: "invariant" "Atomic" Ctor(InvariantKind) => kind_atomic;
    InvariantKindCtorSequential: "invariant" "Sequential" Ctor(InvariantKind) => kind_sequential;
    InvariantPermanent: "invariant" "Permanent" Global;
    // `atomic.lus`
    AtomicAt: "atomic" "At" Global => at;
    AtomicOrder: "atomic" "Order" Type => order;
    AtomicOrderCtorRelaxed: "atomic" "Relaxed" Ctor(AtomicOrder) => relaxed;
    AtomicOrderCtorAcquire: "atomic" "Acquire" Ctor(AtomicOrder) => acquire;
    AtomicOrderCtorRelease: "atomic" "Release" Ctor(AtomicOrder) => release;
    AtomicOrderCtorAcquireRelease: "atomic" "AcquireRelease" Ctor(AtomicOrder) => acquire_release;
    AtomicOrderCtorSequential: "atomic" "Sequential" Ctor(AtomicOrder) => sequential;
    AtomicLoad: "atomic" "load" Global => instructions[0];
    AtomicStore: "atomic" "store" Global => instructions[1];
    AtomicCompareExchange: "atomic" "compare_exchange" Global => instructions[2];
    AtomicFetchAdd: "atomic" "fetch_add" Global => instructions[3];
    AtomicFetchSub: "atomic" "fetch_sub" Global => instructions[4];
    AtomicFence: "atomic" "fence" Global => instructions[5];
    AtomicSeqLoad: "atomic" "seq_load" Global => sequential_instructions[0];
    AtomicSeqStore: "atomic" "seq_store" Global => sequential_instructions[1];
    AtomicSeqCompareExchange: "atomic" "seq_compare_exchange" Global => sequential_instructions[2];
    AtomicSeqFetchAdd: "atomic" "seq_fetch_add" Global => sequential_instructions[3];
    AtomicSeqFetchSub: "atomic" "seq_fetch_sub" Global => sequential_instructions[4];
    AtomicSeen: "atomic" "Seen" Global => seen;
    AtomicSplitSeen: "atomic" "split_seen" Global => split_seen;
    AtomicJoinSeen: "atomic" "join_seen" Global => join_seen;
    AtomicCell: "atomic" "Cell" Global;
    AtomicSeqCell: "atomic" "SeqCell" Global;
    AtomicWrote: "atomic" "Wrote" Global;
    AtomicIn: "atomic" "In" Global;
    AtomicTurn: "atomic" "Turn" Global;
    AtomicPending: "atomic" "Pending" Global;
    AtomicReleased: "atomic" "Released" Global;
    AtomicAcquires: "atomic" "Acquires" Global;
    AtomicReleases: "atomic" "Releases" Global;
    // `trade.lus`
    TradeMake: "trade" "make" Global;
    TradeTrade: "trade" "Trade" Global => trade;
    // `prophecy.lus`
    ProphecyResolve: "prophecy" "resolve" Global => resolve;
    ProphecyProphecy: "prophecy" "Prophecy" Global;
    // `ghost.lus`
    GhostOwn: "ghost" "Own" Global;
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
    /// slots of [`Operation`](crate::integer::Operation).
    pub const OPERATIONS: [Known; 12] = [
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
        Known::MachineEq,
    ];

    /// The wrapping externs of `lang.md` 2.11: `add_wrap`, `sub_wrap` and
    /// `mul_wrap`.
    pub const WRAPPING: [Known; 3] = [
        Known::MachineAddWrap,
        Known::MachineSubWrap,
        Known::MachineMulWrap,
    ];

    /// The checked externs of `lang.md` 2.11, `add_checked` to
    /// `shr_checked`.
    pub const CHECKED: [Known; 7] = [
        Known::MachineAddChecked,
        Known::MachineSubChecked,
        Known::MachineMulChecked,
        Known::MachineDivChecked,
        Known::MachineRemChecked,
        Known::MachineShlChecked,
        Known::MachineShrChecked,
    ];

    /// The conversions of `lang.md` 2.11: `convert`, `convert_checked` and
    /// `convert_wrap`.
    pub const CONVERSIONS: [Known; 3] = [
        Known::MachineConvert,
        Known::MachineConvertChecked,
        Known::MachineConvertWrap,
    ];

    /// The atomic instructions of `lang.md` 4.10 that take an order.
    pub const INSTRUCTIONS: [Known; 6] = [
        Known::AtomicLoad,
        Known::AtomicStore,
        Known::AtomicCompareExchange,
        Known::AtomicFetchAdd,
        Known::AtomicFetchSub,
        Known::AtomicFence,
    ];

    /// The sequential atomic instructions of `lang.md` 4.10, in the order of
    /// [`Known::INSTRUCTIONS`].
    pub const SEQUENTIAL_INSTRUCTIONS: [Known; 5] = [
        Known::AtomicSeqLoad,
        Known::AtomicSeqStore,
        Known::AtomicSeqCompareExchange,
        Known::AtomicSeqFetchAdd,
        Known::AtomicSeqFetchSub,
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
        Known::PreludeLayoutCtorOneWord,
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
    pub fn objective(self) -> Option<bool> {
        match self {
            Known::InvariantInvariant
            | Known::InvariantPermanent
            | Known::InvariantStake
            | Known::GhostOwn
            | Known::MemoryAlloc
            | Known::AtomicCell
            | Known::AtomicSeqCell
            | Known::AtomicWrote
            | Known::ProphecyProphecy
            | Known::ThreadsThread => Some(true),
            Known::MemoryAccess
            | Known::MemoryFrozen
            | Known::InvariantMask
            | Known::InvariantAbove
            | Known::AtomicIn
            | Known::AtomicSeen
            | Known::AtomicTurn
            | Known::AtomicPending
            | Known::AtomicReleased
            | Known::AtomicAcquires
            | Known::AtomicReleases => Some(false),
            _ => None,
        }
    }

    /// True for a declared fact of the library that speaks of a token that
    /// is gone or shared, which the search reads (`lang.md` 4.6).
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

    /// A `Builtins` with every field set, each to an id of its own: the
    /// place of its name in the table.
    fn every_field_set() -> Builtins {
        let mut builtins = Builtins::default();
        for (at, known) in Known::ALL.iter().enumerate() {
            fill(&mut builtins, *known, found_at(at, *known));
        }
        builtins
    }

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
    fn a_name_reads_what_it_fills() {
        let builtins = every_field_set();
        for (at, known) in Known::ALL.iter().enumerate() {
            if let Some(found) = builtins.found(*known) {
                assert_eq!(found, found_at(at, *known), "{known:?}");
            }
        }
    }

    #[test]
    fn a_group_reads_its_names_in_the_order_of_its_field() {
        let builtins = every_field_set();
        assert_eq!(builtins.ctors(Known::WIDTHS), builtins.widths);
        assert_eq!(builtins.globals(Known::OPERATIONS), builtins.operations);
        assert_eq!(builtins.globals(Known::WRAPPING), builtins.wrapping);
        assert_eq!(builtins.globals(Known::CHECKED), builtins.checked);
        assert_eq!(builtins.globals(Known::CONVERSIONS), builtins.conversions);
        assert_eq!(builtins.globals(Known::INSTRUCTIONS), builtins.instructions);
        assert_eq!(
            builtins.globals(Known::SEQUENTIAL_INSTRUCTIONS),
            builtins.sequential_instructions
        );
        assert_eq!(builtins.ctors(Known::LAYOUTS), builtins.layouts);
        assert_eq!(builtins.ctors(Known::SCALARS), builtins.scalars);
        assert_eq!(builtins.globals(Known::FILLED_STEPS), builtins.filled_steps);
        assert_eq!(builtins.ctors(Known::OPTIONS), builtins.options);
        assert_eq!(builtins.ctors(Known::RESULTS), builtins.results);
        assert_eq!(builtins.globals(Known::VALID_STEPS), builtins.valid_steps);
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
        assert_eq!(Known::of("memory", "free"), Some(Known::MemoryFree));
        assert_eq!(Known::of("memory", "Alloc"), Some(Known::MemoryAlloc));
        assert_eq!(
            Known::of("memory", "alloc"),
            Some(Known::MemoryAllocFunction)
        );
        assert_eq!(Known::of("app.memory", "free"), None);
        assert_eq!(Known::of("prelude", "Zero"), None);
        let nat: Vec<Known> = Known::PreludeNat.ctors_of().collect();
        assert_eq!(nat, [Known::PreludeNatCtorZero, Known::PreludeNatCtorSucc]);
    }
}
