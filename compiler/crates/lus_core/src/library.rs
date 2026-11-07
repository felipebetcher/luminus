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

use lus_syntax::ast::BinOp;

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
    /// `Natural` of the prelude.
    PreludeNatural: "prelude" "Natural" Type;
    ///
    /// `array_length` of the prelude, the length of the content of an array.
    PreludeArrayLength: "prelude" "array_length" Global;
    ///
    /// `natural_sum` of the prelude.
    PreludeNaturalSum: "prelude" "natural_sum" Global;
    ///
    /// `truncated_difference` of the prelude, which truncates at zero.
    PreludeTruncatedDifference: "prelude" "truncated_difference" Global;
    ///
    /// `half` of the prelude.
    PreludeHalf: "prelude" "half" Global;
    ///
    /// `power_of_two` of the prelude, which a closed width makes a closed number
    /// (`lang.md` 2.11).
    PreludePowerOfTwo: "prelude" "power_of_two" Global;
    ///
    /// `natural_product`, `natural_total_quotient` and `natural_total_remainder` of the prelude, which compute in binary on
    /// closed numbers as `natural_sum` does (`lang.md` 2.11).
    PreludeNaturalProduct: "prelude" "natural_product" Global;
    ///
    /// `natural_total_quotient` of the prelude: the quotient rounded down, and zero by zero.
    PreludeNaturalTotalQuotient: "prelude" "natural_total_quotient" Global;
    ///
    /// `natural_total_remainder` of the prelude: the remainder, and the dividend by zero.
    PreludeNaturalTotalRemainder: "prelude" "natural_total_remainder" Global;
    ///
    /// `bitwise` of the prelude, the operation its `Bitwise` names on the
    /// low bits of two numbers (`lang.md` 2.11).
    PreludeBitwise: "prelude" "bitwise" Global;
    ///
    /// `signed_difference` of the prelude, the difference of two `Natural` as an `Integer`:
    /// the one function of `Integer` that counts, which every other is written
    /// with (`lang.md` 2.11).
    PreludeSignedDifference: "prelude" "signed_difference" Global;
    ///
    /// `NaturalLessOrEqual` of the prelude, a function by recursion on both
    /// numbers whose value is `Unit` or `Empty` at closed numbers.
    PreludeNaturalLessOrEqual: "prelude" "NaturalLessOrEqual" Global;
    ///
    /// `NaturalLess` of the prelude, a function that gives `NaturalLessOrEqual(successor(m), n)`.
    PreludeNaturalLess: "prelude" "NaturalLess" Global;
    ///
    /// `natural_difference` of the prelude, what `a - b` stands for where a `Natural` is
    /// expected: `truncated_difference` with the proof that `b <= a` (`lang.md` 2.12).
    PreludeNaturalDifference: "prelude" "natural_difference" Global;
    ///
    /// `natural_quotient` and `natural_remainder` of the prelude, what `a / b` and `a % b`
    /// stand for where a `Natural` is expected: `natural_total_quotient` and `natural_total_remainder` with the proof
    /// that `b` is not zero.
    PreludeNaturalQuotient: "prelude" "natural_quotient" Global;
    PreludeNaturalRemainder: "prelude" "natural_remainder" Global;
    ///
    /// `Equal` of the prelude, a `type`.
    PreludeEqual: "prelude" "Equal" Type;
    ///
    /// Its one constructor.
    PreludeEqualReflexivity: "prelude" "Reflexivity" Ctor(PreludeEqual);
    ///
    /// `symmetry` of the prelude, which reads an equality the other way round.
    PreludeSymmetry: "prelude" "symmetry" Global;
    ///
    /// `transitivity` of the prelude, which joins two equalities.
    PreludeTransitivity: "prelude" "transitivity" Global;
    ///
    /// `congruence` of the prelude, which applies a function to both sides
    /// (`lang.md` 3.2).
    PreludeCongruence: "prelude" "congruence" Global;
    ///
    /// `cast` of the prelude, which transports a value along an equality
    /// (`lang.md` 3.4).
    PreludeCast: "prelude" "cast" Global;
    ///
    /// `congruence_with` of the prelude: `congruence` over a function that takes what
    /// it would capture as its first binder (`lang.md` 2.5).
    PreludeCongruenceWith: "prelude" "congruence_with" Global;
    ///
    /// `cast_with` of the prelude: `cast` under a family that takes what it
    /// would capture as its first binder (`lang.md` 2.5).
    PreludeCastWith: "prelude" "cast_with" Global;
    ///
    /// `Quotient` of the prelude: the values of a type, where two related
    /// values are one value (`lang.md` 1.5, 2.6).
    PreludeQuotient: "prelude" "Quotient" Type;
    ///
    /// Its one constructor, `.Class(value)`.
    PreludeQuotientClass: "prelude" "Class" Ctor(PreludeQuotient);
    ///
    /// `Equivalent` of the prelude, the least equivalence that holds a
    /// relation: what `Equal` of two classes computes to (`lang.md` 1.5).
    PreludeEquivalent: "prelude" "Equivalent" Type;
    ///
    /// Its constructor that holds one step of the relation.
    PreludeEquivalentStep: "prelude" "Step" Ctor(PreludeEquivalent);
    ///
    /// `Computes` of the prelude: an equation stated as a rule of
    /// computation, which conversion reads (`lang.md` 1.5).
    PreludeComputes: "prelude" "Computes" Global;
    ///
    /// `Not` of the prelude, a function that gives a function type.
    PreludeNot: "prelude" "Not" Global;
    ///
    /// `Empty` of the prelude, the one goal form with no atom: what a hole of
    /// it decides is that the hypotheses contradict each other (`lang.md`
    /// 3.1).
    PreludeEmpty: "prelude" "Empty" Type;
    ///
    /// `Lexicographic` of the prelude, a `type`.
    PreludeLexicographic: "prelude" "Lexicographic" Type;
    ///
    /// `NoSize` of the prelude, a declared type former.
    PreludeNoSize: "prelude" "NoSize" Global;
    ///
    /// `Filled` of the prelude, a declared type former: every cell of every
    /// array in a value is full (`lang.md` 3.1).
    PreludeFilled: "prelude" "Filled" Global;
    ///
    /// `Accessible` of the prelude, the type of a fuel (`lang.md` 2.8).
    PreludeAccessible: "prelude" "Accessible" Type;
    ///
    /// `every_natural_is_accessible` of the prelude, the first fuel of one measure.
    PreludeEveryNaturalIsAccessible: "prelude" "every_natural_is_accessible" Global;
    ///
    /// `Integer` of the prelude, the integers of specification (`lang.md` 2.11).
    PreludeInteger: "prelude" "Integer" Type;
    ///
    /// `integer_negation` of the prelude.
    PreludeIntegerNegation: "prelude" "integer_negation" Global;
    ///
    /// `integer_sum` of the prelude.
    PreludeIntegerSum: "prelude" "integer_sum" Global;
    ///
    /// `integer_difference` of the prelude, which is not truncated.
    PreludeIntegerDifference: "prelude" "integer_difference" Global;
    ///
    /// `integer_product` of the prelude.
    PreludeIntegerProduct: "prelude" "integer_product" Global;
    ///
    /// `integer_total_quotient` of the prelude, the quotient rounded towards zero.
    PreludeIntegerTotalQuotient: "prelude" "integer_total_quotient" Global;
    ///
    /// `integer_total_remainder` of the prelude, the remainder that goes with `integer_total_quotient`.
    PreludeIntegerTotalRemainder: "prelude" "integer_total_remainder" Global;
    ///
    /// `integer_quotient` and `integer_remainder` of the prelude, what `a / b` and
    /// `a % b` stand for where an `Integer` is expected.
    PreludeIntegerQuotient: "prelude" "integer_quotient" Global;
    PreludeIntegerRemainder: "prelude" "integer_remainder" Global;
    ///
    /// `floored_quotient` of the prelude, the quotient by a `Natural` rounded down.
    PreludeFlooredQuotient: "prelude" "floored_quotient" Global;
    ///
    /// `modulo` of the prelude, the remainder that goes with `floored_quotient`,
    /// a `Natural`.
    PreludeModulo: "prelude" "modulo" Global;
    ///
    /// `FixedIntegerLessOrEqual` of the prelude, the order of `Integer`.
    PreludeIntegerLessOrEqual: "prelude" "IntegerLessOrEqual" Global;
    ///
    /// `FixedIntegerLess` of the prelude, the strict order of `Integer`.
    PreludeIntegerLess: "prelude" "IntegerLess" Global;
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
    /// `Array` of the prelude, the `external` former of the type of `n` values of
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
    /// `decide_natural_equal` of the prelude, the decision a split on an index of a content
    /// is a `match` on (`lang.md` 3.1).
    PreludeDecideNaturalEqual: "prelude" "decide_natural_equal" Global;
    ///
    /// `update_writes_its_index` of the prelude, a step of the contents
    /// (`lang.md` 3.1).
    PreludeUpdateWritesItsIndex: "prelude" "update_writes_its_index" Global;
    ///
    /// `second_update_overwrites_first` of the prelude: two updates of one cell are the
    /// second, which is the content a write at an index over a content of
    /// class `free` leaves (`lang.md` 2.10).
    PreludeSecondUpdateOverwritesFirst: "prelude" "second_update_overwrites_first" Global;
    ///
    /// `update_keeps_other_indices` of the prelude, a step of the contents.
    PreludeUpdateKeepsOtherIndices: "prelude" "update_keeps_other_indices" Global;
    ///
    /// `append_keeps_left_contents` of the prelude, a step of the contents.
    PreludeAppendKeepsLeftContents: "prelude" "append_keeps_left_contents" Global;
    ///
    /// `append_shifts_right_contents` of the prelude, a step of the contents.
    PreludeAppendShiftsRightContents: "prelude" "append_shifts_right_contents" Global;
    ///
    /// `every_content_of_replicate_is_value` of the prelude, a step of the contents.
    PreludeEveryContentOfReplicateIsValue: "prelude" "every_content_of_replicate_is_value" Global;
    ///
    /// `contents_hold_initialized_elements` of the prelude, a step of the contents.
    PreludeContentsHoldInitializedElements: "prelude" "contents_hold_initialized_elements" Global;
    ///
    /// `take_keeps_contents_below_count` of the prelude, a step of the contents.
    PreludeTakeKeepsContentsBelowCount: "prelude" "take_keeps_contents_below_count" Global;
    ///
    /// `one_cell_at_index_is_its_content` of the prelude: a range of one cell holds that cell.
    PreludeOneCellAtIndexIsItsContent: "prelude" "one_cell_at_index_is_its_content" Global;
    ///
    /// `drop_one_more_is_drop_of_successor` of the prelude: dropping one more is dropping the next.
    PreludeDropOneMoreIsDropOfSuccessor: "prelude" "drop_one_more_is_drop_of_successor" Global;
    ///
    /// `take_then_drop_rebuild_list` of the prelude: the two pieces of a cut by
    /// range, mended as they were cut, are the list.
    PreludeTakeThenDropRebuildList: "prelude" "take_then_drop_rebuild_list" Global;
    ///
    /// `pieces_around_cell_rebuild_list` of the prelude: the pieces of a cut around one cell,
    /// mended as they were cut, are the list.
    PreludePiecesAroundCellRebuildList: "prelude" "pieces_around_cell_rebuild_list" Global;
    ///
    /// `pieces_around_new_value_are_update` of the prelude: mended with the cell changed, they
    /// are the list with that cell written.
    PreludePiecesAroundNewValueAreUpdate: "prelude" "pieces_around_new_value_are_update" Global;
    ///
    /// `update_after_cell_moves_into_pieces` of the prelude: mended with a cell after the one
    /// taken changed too, that change comes out of the mend.
    PreludeUpdateAfterCellMovesIntoPieces: "prelude" "update_after_cell_moves_into_pieces" Global;
    ///
    /// `equal_cells_give_equal_mends` of the prelude: the pieces around a cell, with that cell
    /// two equal contents, are equal.
    PreludeEqualCellsGiveEqualMends: "prelude" "equal_cells_give_equal_mends" Global;
    ///
    /// `equal_lists_give_equal_updates` of the prelude: two equal lists written at one index
    /// are equal.
    PreludeEqualListsGiveEqualUpdates: "prelude" "equal_lists_give_equal_updates" Global;
    ///
    /// `equal_contents_give_equal_arrays` of the prelude: an equation between two lists is one
    /// between the arrays they are.
    PreludeEqualContentsGiveEqualArrays: "prelude" "equal_contents_give_equal_arrays" Global;
    ///
    /// `drop_twice_is_drop_of_sum` of the prelude: the back of a back is a back of the
    /// list.
    PreludeDropTwiceIsDropOfSum: "prelude" "drop_twice_is_drop_of_sum" Global;
    ///
    /// `three_pieces_rebuild_list` of the prelude: the three pieces of a cut around a
    /// range, mended as they were cut, are the list.
    PreludeThreePiecesRebuildList: "prelude" "three_pieces_rebuild_list" Global;
    ///
    /// `drop_shifts_contents_by_count` of the prelude, a step of the contents.
    PreludeDropShiftsContentsByCount: "prelude" "drop_shifts_contents_by_count" Global;
    ///
    /// `update_keeps_length` of the prelude, a step of the contents.
    PreludeUpdateKeepsLength: "prelude" "update_keeps_length" Global;
    ///
    /// `prepend_same`, `append_is_associative` and `equal_tails_give_equal_appends` of the prelude: the
    /// steps of the proof that a trace of the `Host` is `append(did, done)`
    /// (`lang.md` 4.2).
    PreludePrependSame: "prelude" "prepend_same" Global;
    PreludeAppendIsAssociative: "prelude" "append_is_associative" Global;
    PreludeEqualTailsGiveEqualAppends: "prelude" "equal_tails_give_equal_appends" Global;
    /// `append_with_empty_left_is_itself` of the prelude: a step of the trace of the Host.
    PreludeAppendWithEmptyLeftIsItself: "prelude" "append_with_empty_left_is_itself" Global;
    /// `append_prepend_front` of the prelude: a step of the trace of the Host.
    PreludeAppendPrependFront: "prelude" "append_prepend_front" Global;
    ///
    /// `length_of_append_is_sum_of_lengths` of the prelude, a step of the contents.
    PreludeLengthOfAppendIsSumOfLengths: "prelude" "length_of_append_is_sum_of_lengths" Global;
    ///
    /// `length_of_take_is_count` of the prelude, a step of the contents.
    PreludeLengthOfTakeIsCount: "prelude" "length_of_take_is_count" Global;
    ///
    /// `length_of_take_is_minimum` of the prelude: the length of a `take`, with no
    /// premise (`lang.md` 2.10).
    PreludeLengthOfTakeIsMinimum: "prelude" "length_of_take_is_minimum" Global;
    ///
    /// `length_of_drop_is_difference` of the prelude, a step of the contents.
    PreludeLengthOfDropIsDifference: "prelude" "length_of_drop_is_difference" Global;
    ///
    /// `contents_keep_length` of the prelude, a step of the contents.
    PreludeContentsKeepLength: "prelude" "contents_keep_length" Global;
    ///
    /// `length_of_replicate_is_count` of the prelude, a step of the contents.
    PreludeLengthOfReplicateIsCount: "prelude" "length_of_replicate_is_count" Global;
    ///
    /// `setting_element_keeps_length` of the prelude, a step of the contents.
    PreludeSettingElementKeepsLength: "prelude" "setting_element_keeps_length" Global;
    ///
    /// `update_inside_items_sets_element` of the prelude, a step of the contents.
    PreludeUpdateInsideItemsSetsElement: "prelude" "update_inside_items_sets_element" Global;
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
    PreludeRepOf: "prelude" "rep" Global;
    ///
    /// `Rep` of the prelude, the type of a value seen through a layout.
    PreludeRep: "prelude" "Rep" Global;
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
    PreludeValueWithoutArrayIsFilled: "prelude" "value_without_array_is_filled" Global;
    PreludeTypeWithoutArrayIsSolid: "prelude" "type_without_array_is_solid" Global;
    PreludePrependKeepsCellsFilled: "prelude" "prepend_keeps_cells_filled" Global;
    PreludeAppendKeepsCellsFilled: "prelude" "append_keeps_cells_filled" Global;
    PreludeContentsOfSolidTypeAreFilled: "prelude" "contents_of_solid_type_are_filled" Global;
    PreludeReplicateOfFilledIsFilled: "prelude" "replicate_of_filled_is_filled" Global;
    PreludeTakeKeepsCellsFilled: "prelude" "take_keeps_cells_filled" Global;
    PreludeDropKeepsCellsFilled: "prelude" "drop_keeps_cells_filled" Global;
    PreludeUpdateWithFilledKeepsCellsFilled: "prelude" "update_with_filled_keeps_cells_filled" Global;
    PreludeHasArray: "prelude" "has_array" Global;
    ///
    /// `content_of_filled_cells_is_full` of the prelude: a cell of full cells, at an index inside
    /// them, is full (`lang.md` 3.1).
    PreludeContentOfFilledCellsIsFull: "prelude" "content_of_filled_cells_is_full" Global;
    ///
    /// `nth` of the prelude, the element of a list at an index.
    PreludeNth: "prelude" "nth" Global;
    ///
    /// `element_of_filled_contents_is_filled` of the prelude: an element of filled values, at an index
    /// inside them, is filled (`lang.md` 3.1).
    PreludeElementOfFilledContentsIsFilled: "prelude" "element_of_filled_contents_is_filled" Global;
    ///
    /// `full_content_is_initialized_filled_value` of the prelude: a full content taken apart into its
    /// value, the proof that the value is filled, and the equation with
    /// `.Initialized` of it (`lang.md` 4.6).
    PreludeFullContentIsInitializedFilledValue: "prelude" "full_content_is_initialized_filled_value" Global;
    ///
    /// Its `zero` constructor.
    PreludeNaturalZero: "prelude" "Zero" Ctor(PreludeNatural);
    ///
    /// Its `successor` constructor.
    PreludeNaturalSuccessor: "prelude" "Successor" Ctor(PreludeNatural);
    ///
    /// Its `accessible` constructor, which a loop body takes apart to reach `below`.
    PreludeAccessibleAccessible: "prelude" "Accessible" Ctor(PreludeAccessible);
    ///
    /// `.Uninitialized`, the constructor of an empty cell, of `Content`.
    PreludeContentUninitialized: "prelude" "Uninitialized" Ctor(PreludeContent);
    ///
    /// `.Initialized`, the constructor of a full cell, of `Content`. A value where a
    /// `Content` is expected is its `.Initialized`.
    PreludeContentInitialized: "prelude" "Initialized" Ctor(PreludeContent);
    ///
    /// Its `Nil` constructor.
    PreludeListNil: "prelude" "Nil" Ctor(PreludeList);
    ///
    /// Its `Prepend` constructor.
    PreludeListPrepend: "prelude" "Prepend" Ctor(PreludeList);
    ///
    /// Its `.Full` constructor.
    PreludeFullFull: "prelude" "Full" Ctor(PreludeFull);
    ///
    /// Its `.NonNegative` constructor, of a `Natural`.
    PreludeIntegerNonNegative: "prelude" "NonNegative" Ctor(PreludeInteger);
    ///
    /// Its `.Negative` constructor, of the `Natural` before the distance to zero:
    /// `.Negative(predecessor)` is `-(predecessor + 1)`.
    PreludeIntegerNegative: "prelude" "Negative" Ctor(PreludeInteger);
    ///
    /// `.Unit` of the prelude, the value of a record with no field seen so.
    PreludeUnitUnit: "prelude" "Unit" Ctor(PreludeUnit);
    PreludeOptionNone: "prelude" "None" Ctor(PreludeOption);
    PreludeOptionSome: "prelude" "Some" Ctor(PreludeOption);
    PreludeResultOk: "prelude" "Ok" Ctor(PreludeResult);
    PreludeResultError: "prelude" "Error" Ctor(PreludeResult);
    ///
    /// `.Yes` of `Bool` of the prelude.
    PreludeBoolYes: "prelude" "Yes" Ctor(PreludeBool);
    ///
    /// `.No` of `Bool`.
    PreludeBoolNo: "prelude" "No" Ctor(PreludeBool);
    PreludeScalarNumber: "prelude" "Number" Ctor(PreludeScalar);
    PreludeScalarByte: "prelude" "Byte" Ctor(PreludeScalar);
    PreludeScalarAddress: "prelude" "Address" Ctor(PreludeScalar);
    PreludeScalarCode: "prelude" "Code" Ctor(PreludeScalar);
    PreludeLayoutScalar: "prelude" "Scalar" Ctor(PreludeLayout);
    PreludeLayoutArray: "prelude" "Array" Ctor(PreludeLayout);
    PreludeLayoutUnaligned: "prelude" "Unaligned" Ctor(PreludeLayout);
    PreludeLayoutRecord: "prelude" "Record" Ctor(PreludeLayout);
    PreludeLayoutField: "prelude" "Field" Ctor(PreludeLayout);
    PreludeLayoutErased: "prelude" "Erased" Ctor(PreludeLayout);
    PreludeLayoutEnd: "prelude" "End" Ctor(PreludeLayout);
    PreludeLayoutTagged: "prelude" "Tagged" Ctor(PreludeLayout);
    PreludeLayoutUntagged: "prelude" "Untagged" Ctor(PreludeLayout);
    PreludeLayoutChoice: "prelude" "Choice" Ctor(PreludeLayout);
    PreludeLayoutLast: "prelude" "Last" Ctor(PreludeLayout);
    PreludeLayoutNiche: "prelude" "Niche" Ctor(PreludeLayout);
    ///
    /// `Lexicographic.LexicographicFirst`: the first measure goes down.
    PreludeLexicographicLexicographicFirst: "prelude" "LexicographicFirst" Ctor(PreludeLexicographic);
    ///
    /// `Lexicographic.LexicographicSecond`: the first measure stays and the second goes down.
    PreludeLexicographicLexicographicSecond: "prelude" "LexicographicSecond" Ctor(PreludeLexicographic);
    // `fixed_integers.lus`
    ///
    /// `FixedIntegersFixedInteger` of `fixed_integers.lus`, the one declared former of the integer
    /// types: injective, as every declared former is (`lang.md` 2.11 and
    /// 3.4).
    FixedIntegersFixedInteger: "fixed_integers" "FixedInteger" Global;
    ///
    /// `Sign` of `fixed_integers.lus`, the type of the first key of `FixedIntegersFixedInteger`.
    FixedIntegersSign: "fixed_integers" "Sign" Type;
    ///
    /// `Width` of `fixed_integers.lus`, the type of the second key of `FixedIntegersFixedInteger`.
    FixedIntegersWidth: "fixed_integers" "Width" Type;
    ///
    /// `bits` of `fixed_integers.lus`, the number of bits of a `Width`: at a width
    /// that is not closed, `power_of_two(bits(width))` bounds `natural(x)`
    /// (`lang.md` 3.1).
    FixedIntegersBits: "fixed_integers" "bits" Global;
    ///
    /// `natural` of `fixed_integers.lus`, the value of an integer of an unsigned type
    /// as a `Natural`. Where the library declares the integer types by their
    /// keys it takes the width first (`lang.md` 2.11).
    FixedIntegersNatural: "fixed_integers" "natural" Global;
    ///
    /// `pattern` of `fixed_integers.lus`, the bits of an integer as a `Natural`: what
    /// `lane` of a vector that `splat` or `insert` gives is (`lang.md`
    /// 2.10).
    FixedIntegersPattern: "fixed_integers" "pattern" Global;
    ///
    /// `equal_naturals_give_equal_unsigned` of `fixed_integers.lus`, a lemma that reads an equality of two
    /// `u64` from the equality of their numbers: what `Not(Equal(u64, a, b))`
    /// means to decided arithmetic (`lang.md` 3.1).
    FixedIntegersEqualNaturalsGiveEqualUnsigned: "fixed_integers" "equal_naturals_give_equal_unsigned" Global;
    ///
    /// `integer_injective` of `fixed_integers.lus`, the same for two integers of one type of
    /// either sign, from the equality of their values as `Integer`. It takes the
    /// sign and the width before them, and a signed type cites it.
    FixedIntegersIntegerInjective: "fixed_integers" "integer_injective" Global;
    ///
    /// `not_differing_unsigned_are_equal_naturals` of `fixed_integers.lus`, a lemma that reads `Not(Not(Equal(a,
    /// b)))` of two values of an unsigned type as the equality of their
    /// numbers: what the `.No` branch of `!=` means to decided arithmetic
    /// (`lang.md` 3.1).
    FixedIntegersNotDifferingUnsignedAreEqualNaturals: "fixed_integers" "not_differing_unsigned_are_equal_naturals" Global;
    ///
    /// `not_differing_values_are_equal_integers` of `fixed_integers.lus`, the same of either sign, as the
    /// equality of their values as `Integer`. It takes the sign and the width
    /// before them, and a signed type cites it.
    FixedIntegersNotDifferingValuesAreEqualIntegers: "fixed_integers" "not_differing_values_are_equal_integers" Global;
    ///
    /// `integer` of `fixed_integers.lus`, the value of an integer of either sign as an
    /// `Integer` (`lang.md` 2.11).
    FixedIntegersInteger: "fixed_integers" "integer" Global;
    ///
    /// `natural_operation` of `fixed_integers.lus`, what an operation of arithmetic computes
    /// of two `Natural`: the function its `operation` names (`lang.md` 2.11).
    FixedIntegersNaturalOperation: "fixed_integers" "natural_operation" Global;
    ///
    /// `integer_operation` of `fixed_integers.lus`, what an operation of arithmetic computes
    /// of two `Integer`: the function its `operation` names (`lang.md` 2.11).
    FixedIntegersIntegerOperation: "fixed_integers" "integer_operation" Global;
    ///
    /// `FixedIntegerLess` and `FixedIntegerLessOrEqual` of `fixed_integers.lus`, the claims of `a < b` and of
    /// `a <= b` on two integers of one type (`lang.md` 2.12).
    FixedIntegersFixedIntegerLess: "fixed_integers" "FixedIntegerLess" Global;
    FixedIntegersFixedIntegerLessOrEqual: "fixed_integers" "FixedIntegerLessOrEqual" Global;
    FixedIntegersWrappingSum: "fixed_integers" "wrapping_sum" Global;
    FixedIntegersWrappingDifference: "fixed_integers" "wrapping_difference" Global;
    FixedIntegersWrappingProduct: "fixed_integers" "wrapping_product" Global;
    FixedIntegersCheckedSum: "fixed_integers" "checked_sum" Global;
    FixedIntegersCheckedDifference: "fixed_integers" "checked_difference" Global;
    FixedIntegersCheckedProduct: "fixed_integers" "checked_product" Global;
    FixedIntegersCheckedQuotient: "fixed_integers" "checked_quotient" Global;
    FixedIntegersCheckedRemainder: "fixed_integers" "checked_remainder" Global;
    FixedIntegersCheckedShiftLeft: "fixed_integers" "checked_shift_left" Global;
    FixedIntegersCheckedShiftRight: "fixed_integers" "checked_shift_right" Global;
    FixedIntegersConvert: "fixed_integers" "convert" Global;
    FixedIntegersCheckedConvert: "fixed_integers" "checked_convert" Global;
    FixedIntegersWrappingConvert: "fixed_integers" "wrapping_convert" Global;
    FixedIntegersFixedIntegerSum: "fixed_integers" "fixed_integer_sum" Global;
    FixedIntegersFixedIntegerDifference: "fixed_integers" "fixed_integer_difference" Global;
    FixedIntegersFixedIntegerProduct: "fixed_integers" "fixed_integer_product" Global;
    FixedIntegersFixedIntegerQuotient: "fixed_integers" "fixed_integer_quotient" Global;
    FixedIntegersFixedIntegerRemainder: "fixed_integers" "fixed_integer_remainder" Global;
    FixedIntegersAnd: "fixed_integers" "and" Global;
    FixedIntegersOr: "fixed_integers" "or" Global;
    FixedIntegersXor: "fixed_integers" "xor" Global;
    FixedIntegersShiftLeft: "fixed_integers" "shift_left" Global;
    FixedIntegersShiftRight: "fixed_integers" "shift_right" Global;
    FixedIntegersDecideFixedIntegerLess: "fixed_integers" "decide_fixed_integer_less" Global;
    FixedIntegersDecideFixedIntegerLessOrEqual: "fixed_integers" "decide_fixed_integer_less_or_equal" Global;
    FixedIntegersDecideFixedIntegerEqual: "fixed_integers" "decide_fixed_integer_equal" Global;
    FixedIntegersDecideFixedIntegerNotEqual: "fixed_integers" "decide_fixed_integer_not_equal" Global;
    FixedIntegersNot: "fixed_integers" "not" Global;
    FixedIntegersCountOnes: "fixed_integers" "count_ones" Global;
    FixedIntegersCountLeadingZeros: "fixed_integers" "count_leading_zeros" Global;
    FixedIntegersCountTrailingZeros: "fixed_integers" "count_trailing_zeros" Global;
    FixedIntegersSwapBytes: "fixed_integers" "swap_bytes" Global;
    FixedIntegersReverseBits: "fixed_integers" "reverse_bits" Global;
    FixedIntegersFixedIntegerMinimum: "fixed_integers" "fixed_integer_minimum" Global;
    FixedIntegersFixedIntegerMaximum: "fixed_integers" "fixed_integer_maximum" Global;
    FixedIntegersRotateLeft: "fixed_integers" "rotate_left" Global;
    FixedIntegersRotateRight: "fixed_integers" "rotate_right" Global;
    FixedIntegersWideProduct: "fixed_integers" "wide_product" Global;
    FixedIntegersSumWithCarry: "fixed_integers" "sum_with_carry" Global;
    FixedIntegersDifferenceWithBorrow: "fixed_integers" "difference_with_borrow" Global;
    ///
    /// Its `.Unsigned` constructor.
    FixedIntegersSignUnsigned: "fixed_integers" "Unsigned" Ctor(FixedIntegersSign);
    ///
    /// Its `.Signed` constructor.
    FixedIntegersSignSigned: "fixed_integers" "Signed" Ctor(FixedIntegersSign);
    FixedIntegersWidthBits8: "fixed_integers" "Bits8" Ctor(FixedIntegersWidth);
    FixedIntegersWidthBits16: "fixed_integers" "Bits16" Ctor(FixedIntegersWidth);
    FixedIntegersWidthBits32: "fixed_integers" "Bits32" Ctor(FixedIntegersWidth);
    FixedIntegersWidthBits64: "fixed_integers" "Bits64" Ctor(FixedIntegersWidth);
    // `floats.lus`
    ///
    /// `Float` of `floats.lus`, the one declared former of the float types:
    /// a layout of the backend's table (`lang.md` 2.11 and section 5).
    FloatsFloat: "floats" "Float" Global;
    ///
    /// `Precision` of `floats.lus`, the type of the key of `Float`.
    FloatsPrecision: "floats" "Precision" Type;
    FloatsPrecisionSingle: "floats" "Single" Ctor(FloatsPrecision);
    FloatsPrecisionDouble: "floats" "Double" Ctor(FloatsPrecision);
    ///
    /// `bits_of` of `floats.lus`, the number the bits of a float spell: of
    /// a float literal, its bits (`lang.md` 2.11).
    FloatsBitsOf: "floats" "bits_of" Global;
    ///
    /// `Before`, `BeforeOrSame` and `Same` of `floats.lus`, the claims of
    /// `a < b`, `a <= b` and `a == b` on two floats (`lang.md` 2.12).
    FloatsBefore: "floats" "Before" Global;
    FloatsBeforeOrSame: "floats" "BeforeOrSame" Global;
    FloatsSame: "floats" "Same" Global;
    FloatsToBits: "floats" "to_bits" Global;
    FloatsFromBits: "floats" "from_bits" Global;
    FloatsNegation: "floats" "negation" Global;
    FloatsAbsolute: "floats" "absolute" Global;
    FloatsCopySign: "floats" "copy_sign" Global;
    FloatsIsNegative: "floats" "is_negative" Global;
    FloatsIsNan: "floats" "is_nan" Global;
    FloatsIsInfinite: "floats" "is_infinite" Global;
    FloatsIsZero: "floats" "is_zero" Global;
    FloatsIsSubnormal: "floats" "is_subnormal" Global;
    FloatsDecideBefore: "floats" "decide_before" Global;
    FloatsDecideBeforeOrSame: "floats" "decide_before_or_same" Global;
    FloatsDecideSame: "floats" "decide_same" Global;
    FloatsDecideNotSame: "floats" "decide_not_same" Global;
    FloatsToInteger: "floats" "to_integer" Global;
    FloatsFromInteger: "floats" "from_integer" Global;
    FloatsFloatSum: "floats" "float_sum" Global;
    FloatsFloatDifference: "floats" "float_difference" Global;
    FloatsFloatProduct: "floats" "float_product" Global;
    FloatsFloatQuotient: "floats" "float_quotient" Global;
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
    SimdLanesX2: "simd" "X2" Ctor(SimdLanes);
    SimdLanesX4: "simd" "X4" Ctor(SimdLanes);
    SimdLanesX8: "simd" "X8" Ctor(SimdLanes);
    SimdLanesX16: "simd" "X16" Ctor(SimdLanes);
    SimdLanesX32: "simd" "X32" Ctor(SimdLanes);
    SimdLanesX64: "simd" "X64" Ctor(SimdLanes);
    ///
    /// `vector_bits` of `simd.lus`, the number the lanes of a vector spell,
    /// lane 0 lowest: what `rep` gives the bytes of (`lang.md` 2.10).
    SimdVectorBits: "simd" "vector_bits" Global;
    ///
    /// `lane` of `simd.lus`, the bits of one lane as a `Natural`. It computes on
    /// what `splat` and `insert` give, at a closed lane below the count
    /// (`lang.md` 2.10).
    SimdLane: "simd" "lane" Global;
    SimdSplat: "simd" "splat" Global;
    SimdExtract: "simd" "extract" Global;
    SimdInsert: "simd" "insert" Global;
    SimdShuffle: "simd" "shuffle" Global;
    SimdWrappingSum: "simd" "wrapping_sum" Global;
    SimdWrappingDifference: "simd" "wrapping_difference" Global;
    SimdWrappingProduct: "simd" "wrapping_product" Global;
    SimdLanesMinimum: "simd" "lanes_minimum" Global;
    SimdLanesMaximum: "simd" "lanes_maximum" Global;
    SimdAnd: "simd" "and" Global;
    SimdOr: "simd" "or" Global;
    SimdXor: "simd" "xor" Global;
    SimdNot: "simd" "not" Global;
    SimdShiftLeft: "simd" "shift_left" Global;
    SimdShiftRight: "simd" "shift_right" Global;
    SimdRotateLeft: "simd" "rotate_left" Global;
    SimdRotateRight: "simd" "rotate_right" Global;
    SimdCountOnes: "simd" "count_ones" Global;
    SimdCountLeadingZeros: "simd" "count_leading_zeros" Global;
    SimdCountTrailingZeros: "simd" "count_trailing_zeros" Global;
    SimdSwapBytes: "simd" "swap_bytes" Global;
    SimdReverseBits: "simd" "reverse_bits" Global;
    SimdLanesLess: "simd" "lanes_less" Global;
    SimdLanesEqual: "simd" "lanes_equal" Global;
    SimdSelect: "simd" "select" Global;
    SimdReduceSum: "simd" "reduce_sum" Global;
    SimdReduceAnd: "simd" "reduce_and" Global;
    SimdReduceOr: "simd" "reduce_or" Global;
    SimdReduceXor: "simd" "reduce_xor" Global;
    SimdReduceMinimum: "simd" "reduce_minimum" Global;
    SimdReduceMaximum: "simd" "reduce_maximum" Global;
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
    /// `decide_address_equal` of `memory.lus`, what `a == b` stands for on two addresses
    /// (`lang.md` 2.12).
    MemoryDecideAddressEqual: "memory" "decide_address_equal" Global;
    ///
    /// `decide_address_not_equal` of `memory.lus`, what `a != b` stands for on two addresses.
    MemoryDecideAddressNotEqual: "memory" "decide_address_not_equal" Global;
    ///
    /// `Part` of `memory.lus`, the positive rationals: how much of a right a
    /// token is, written as a continued fraction (`lang.md` 2.10).
    MemoryPart: "memory" "Part" Type;
    ///
    /// `Part.Whole`: the part `n + 1`.
    MemoryPartWhole: "memory" "Whole" Ctor(MemoryPart);
    ///
    /// `Part.Fraction`: the part `whole + 1/rest`, with `rest` above 1.
    MemoryPartFraction: "memory" "Fraction" Ctor(MemoryPart);
    ///
    /// `Above` of `memory.lus`, the rationals above 1, the tail of a part.
    MemoryAbove: "memory" "Above" Type;
    ///
    /// `Above.Last`: `n + 2`.
    MemoryAboveLast: "memory" "Last" Ctor(MemoryAbove);
    ///
    /// `Above.More`: `n + 1 + 1/rest`, with `rest` above 1.
    MemoryAboveMore: "memory" "More" Ctor(MemoryAbove);
    ///
    /// `part_sum` of `memory.lus`, the sum of two parts.
    MemoryPartSum: "memory" "part_sum" Global;
    ///
    /// `part_half` of `memory.lus`, the half of a part.
    MemoryPartHalf: "memory" "part_half" Global;
    ///
    /// `part_product` of `memory.lus`, the product of two parts: the part of a
    /// token held inside a content whose access has a part.
    MemoryPartProduct: "memory" "part_product" Global;
    ///
    /// `PartLessOrEqual` of `memory.lus`, the order of parts.
    MemoryPartLessOrEqual: "memory" "PartLessOrEqual" Global;
    ///
    /// `PartLess` of `memory.lus`, the strict order of parts.
    MemoryPartLess: "memory" "PartLess" Global;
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
    /// `Pointer` of `memory.lus`, the former of the type of an address: one word,
    /// never null, of class `free` whatever it points to (`lang.md` 2.10).
    MemoryPointer: "memory" "Pointer" Global;
    ///
    /// `Access` of `memory.lus`, the token that is the right to use a cell
    /// (`lang.md` 2.10).
    MemoryAccess: "memory" "Access" Global;
    ///
    /// `Allocation` of `memory.lus`, the token that is the right to free an
    /// allocation (`lang.md` 4.2).
    MemoryAllocation: "memory" "Allocation" Global;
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
    /// `Piece` of `memory.lus`: a token a cut gave out with its type, as the
    /// `taken` of a `Shell`, a `List` of them, names it (`lang.md` 2.10).
    MemoryPiece: "memory" "Piece" Type;
    ///
    /// Its one constructor, `.Piece(T, token)`.
    MemoryPiecePiece: "memory" "Piece" Ctor(MemoryPiece);
    ///
    /// `read` of `memory.lus`, a read at a type of class `free`: what `p.dereference`
    /// stands for where a value is expected (`lang.md` 2.10).
    MemoryRead: "memory" "read" Global;
    ///
    /// `move_out` of `memory.lus`, a read at any other type.
    MemoryMoveOut: "memory" "move_out" Global;
    ///
    /// `write` of `memory.lus`, a write over `.Uninitialized`: what `mutable p.dereference = e`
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
    /// `index` of `memory.lus`, what `x[i].pointer` stands for.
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
    /// `cell_of_offset_range_is_shifted_cell` of `memory.lus`, a law of addresses: a cell of a
    /// range is a cell of the array.
    MemoryCellOfOffsetRangeIsShiftedCell: "memory" "cell_of_offset_range_is_shifted_cell" Global;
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
    /// `split_allocation` of `memory.lus`, the split of an `Allocation` by part.
    MemorySplitAllocation: "memory" "split_allocation" Global;
    ///
    /// `join_allocation` of `memory.lus`, the join of two parts of an `Allocation`.
    MemoryJoinAllocation: "memory" "join_allocation" Global;
    ///
    /// `bounded` of `memory.lus`, the fact that the part of an access held
    /// is at most 1 (`lang.md` 4.6).
    MemoryBounded: "memory" "bounded" Global;
    ///
    /// `apart` of `memory.lus`, the fact that two accesses whose parts sum
    /// above 1 are at two addresses.
    MemoryApart: "memory" "apart" Global;
    ///
    /// `held_ranges_do_not_overlap` of `memory.lus`, the same of two ranges of one array.
    MemoryHeldRangesDoNotOverlap: "memory" "held_ranges_do_not_overlap" Global;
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
    MemoryAllocate: "memory" "allocate" Global;
    ///
    /// `allocate_array` of `memory.lus`, which gives a new array of the heap.
    MemoryAllocateArray: "memory" "allocate_array" Global;
    ///
    /// `resize_array` of `memory.lus`, `realloc`.
    MemoryResizeArray: "memory" "resize_array" Global;
    ///
    /// `deallocate` of `memory.lus`, which ends a cell of the heap.
    MemoryDeallocate: "memory" "deallocate" Global;
    ///
    /// `deallocate_array` of `memory.lus`, which ends an array of the heap.
    MemoryDeallocateArray: "memory" "deallocate_array" Global;
    MemoryDeallocateLibc: "memory" "deallocate_libc" Global;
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
    /// `value_at_of_bytes_is_itself` of `bytes.lus`, the law that the cell over the
    /// bytes of a cell is that cell.
    BytesValueAtOfBytesIsItself: "bytes" "value_at_of_bytes_is_itself" Global;
    ///
    /// `bytes_of_value_at_is_itself` of `bytes.lus`, the law that the bytes of the
    /// cell over some bytes are those bytes (`lang.md` 2.10).
    BytesBytesOfValueAtIsItself: "bytes" "bytes_of_value_at_is_itself" Global;
    ///
    /// `from_to_bytes` of `bytes.lus`, the law that the value the bytes of
    /// a value are is that value.
    BytesFromToBytes: "bytes" "from_to_bytes" Global;
    ///
    /// `bytes_keep_alignment` of `bytes.lus`, the lemma that the bytes of a cell
    /// are aligned for its type where the cell is.
    BytesBytesKeepAlignment: "bytes" "bytes_keep_alignment" Global;
    ///
    /// `Valid` of `bytes.lus`: bytes that are a value of a type, a type of
    /// one constructor (`lang.md` 3.5).
    BytesValid: "bytes" "Valid" Type;
    ///
    /// Its constructor, of the value and the proofs.
    BytesValidValid: "bytes" "Valid" Ctor(BytesValid);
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
    BytesNumbersReadAsInteger: "bytes" "numbers_read_as_integer" Global;
    BytesNumbersAtReadAsInteger: "bytes" "numbers_at_read_as_integer" Global;
    BytesPiecesOfRetypedAddressAreSame: "bytes" "pieces_of_retyped_address_are_same" Global;
    BytesRetypedAddressIsBounded: "bytes" "retyped_address_is_bounded" Global;
    BytesRetypedSmallerAddressKeepsBound: "bytes" "retyped_smaller_address_keeps_bound" Global;
    BytesBounded: "bytes" "Bounded" Global;
    BytesBoundedScalar: "bytes" "BoundedScalar" Global;
    BytesLengthOfBytesIsSize: "bytes" "length_of_bytes_is_size" Global;
    BytesToBytesReadsBack: "bytes" "to_bytes_reads_back" Global;
    BytesNumberAt: "bytes" "number_at" Global;
    BytesNumberAtReadsAsByte: "bytes" "number_at_reads_as_byte" Global;
    BytesReadAndPaddedBytesAreToBytes: "bytes" "read_and_padded_bytes_are_to_bytes" Global;
    ///
    /// `array_of_plain_is_plain` of `bytes.lus`, the lemma that an array of a type of
    /// which every list of numbers is a value is such a type too: the proof
    /// of `Valid` at an array over numbers (`lang.md` 3.5).
    BytesArrayOfPlainIsPlain: "bytes" "array_of_plain_is_plain" Global;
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
    /// `tag_after`, `tag_past` and `tag_past_last` of `bytes.lus`: a tag
    /// that is the number of a variable, read one constructor at a time.
    BytesTagAfter: "bytes" "tag_after" Global;
    BytesTagPast: "bytes" "tag_past" Global;
    BytesTagPastLast: "bytes" "tag_past_last" Global;
    ///
    /// `fixed_integer_bytes` of `bytes.lus`, the bytes of an integer: what `rep`
    /// gives of one.
    BytesFixedIntegerBytes: "bytes" "fixed_integer_bytes" Global;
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
    /// `as_uninitialized` of `bytes.lus`, the same move over bytes that nothing
    /// defined.
    BytesAsUninitialized: "bytes" "as_uninitialized" Global;
    BytesValue: "bytes" "value" Global;
    BytesUnpack: "bytes" "unpack" Global;
    BytesCopyBytes: "bytes" "copy_bytes" Global;
    BytesFreezeBytes: "bytes" "freeze_bytes" Global;
    // `effects.lus`
    ///
    /// `Text` of `effects.lus`, the type of a string literal.
    EffectsText: "effects" "Text" Global;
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
    DeviceDeviceDevice: "device" "Device" Ctor(DeviceDevice);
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
    InvariantBoundTop: "invariant" "Top" Ctor(InvariantBound);
    ///
    /// Its `At` constructor, the bound of a level.
    InvariantBoundAt: "invariant" "At" Ctor(InvariantBound);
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
    InvariantKindAtomic: "invariant" "Atomic" Ctor(InvariantKind);
    ///
    /// Its `Sequential` constructor.
    InvariantKindSequential: "invariant" "Sequential" Ctor(InvariantKind);
    InvariantPermanent: "invariant" "Permanent" Global;
    // `atomic.lus`
    ///
    /// `At` of `atomic.lus`: a type as a thread that has seen a view holds
    /// it, which is objective whatever the type is.
    AtomicAt: "atomic" "At" Global;
    ///
    /// `MemoryOrder` of `atomic.lus`, the memory order an instruction takes as a
    /// key (`lang.md` 4.10).
    AtomicMemoryOrder: "atomic" "MemoryOrder" Type;
    ///
    /// Its `Relaxed` constructor.
    AtomicMemoryOrderRelaxed: "atomic" "Relaxed" Ctor(AtomicMemoryOrder);
    ///
    /// Its `Acquire` constructor.
    AtomicMemoryOrderAcquire: "atomic" "Acquire" Ctor(AtomicMemoryOrder);
    ///
    /// Its `Release` constructor.
    AtomicMemoryOrderRelease: "atomic" "Release" Ctor(AtomicMemoryOrder);
    ///
    /// Its `AcquireRelease` constructor.
    AtomicMemoryOrderAcquireRelease: "atomic" "AcquireRelease" Ctor(AtomicMemoryOrder);
    ///
    /// Its `Sequential` constructor.
    AtomicMemoryOrderSequential: "atomic" "Sequential" Ctor(AtomicMemoryOrder);
    AtomicLoad: "atomic" "load" Global;
    AtomicStore: "atomic" "store" Global;
    AtomicCompareExchange: "atomic" "compare_exchange" Global;
    AtomicReadModifyWrite: "atomic" "read_modify_write" Global;
    AtomicFence: "atomic" "fence" Global;
    AtomicSequentialLoad: "atomic" "sequential_load" Global;
    AtomicSequentialStore: "atomic" "sequential_store" Global;
    AtomicSequentialCompareExchange: "atomic" "sequential_compare_exchange" Global;
    AtomicSequentialReadModifyWrite: "atomic" "sequential_read_modify_write" Global;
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
    AtomicSequentialCell: "atomic" "SequentialCell" Global;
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
    LogicalOwn: "logical" "Own" Global;
    // `driver.lus`
    ///
    /// `Future` of `driver.lus`, what a call of an async function gives: an
    /// `await` on a value of it runs the machine it names (`lang.md` 2.5).
    DriverFuture: "driver" "Future" Type;
    ///
    /// `Operation` of `driver.lus`, the operation of a request: an `await` on a
    /// request whose operation it cannot see switches on its constructors
    /// (`lang.md` 2.5).
    DriverOperation: "driver" "Operation" Type;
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
    /// `decide_integer_equal` of the prelude, the decision of the equality of two `Integer`.
    PreludeDecideIntegerEqual: "prelude" "decide_integer_equal" Global;
    PreludeOrder: "prelude" "Order" Type;
    PreludeDecidableOrder: "prelude" "DecidableOrder" Type;
    PreludeDecidableEquality: "prelude" "DecidableEquality" Type;
    PreludeAddition: "prelude" "Addition" Type;
    PreludeSubtraction: "prelude" "Subtraction" Type;
    PreludeMultiplication: "prelude" "Multiplication" Type;
    PreludeDivision: "prelude" "Division" Type;
    PreludeRemainder: "prelude" "Remainder" Type;
    ///
    /// The instances the table gives at `Natural`, `Integer` and `Part`, one
    /// for each number and trait.
    PreludeOrderOfNatural: "prelude" "order_of_natural" Global;
    PreludeAdditionOfNatural: "prelude" "addition_of_natural" Global;
    PreludeSubtractionOfNatural: "prelude" "subtraction_of_natural" Global;
    PreludeMultiplicationOfNatural: "prelude" "multiplication_of_natural" Global;
    PreludeDivisionOfNatural: "prelude" "division_of_natural" Global;
    PreludeRemainderOfNatural: "prelude" "remainder_of_natural" Global;
    PreludeOrderOfInteger: "prelude" "order_of_integer" Global;
    PreludeAdditionOfInteger: "prelude" "addition_of_integer" Global;
    PreludeSubtractionOfInteger: "prelude" "subtraction_of_integer" Global;
    PreludeMultiplicationOfInteger: "prelude" "multiplication_of_integer" Global;
    PreludeDivisionOfInteger: "prelude" "division_of_integer" Global;
    PreludeRemainderOfInteger: "prelude" "remainder_of_integer" Global;
    MemoryOrderOfPart: "memory" "order_of_part" Global;
    MemoryAdditionOfPart: "memory" "addition_of_part" Global;
    MemoryMultiplicationOfPart: "memory" "multiplication_of_part" Global;
    ///
    /// The instances the table gives at the integer types: each a function
    /// of the sign and the width, so the table fills at open keys too
    /// (`lang.md` 4.7).
    FixedIntegersOrderOfFixedInteger: "fixed_integers" "order_of_fixed_integer" Global;
    FixedIntegersDecidableOrderOfFixedInteger: "fixed_integers" "decidable_order_of_fixed_integer" Global;
    FixedIntegersDecidableEqualityOfFixedInteger: "fixed_integers" "decidable_equality_of_fixed_integer" Global;
    FixedIntegersAdditionOfFixedInteger: "fixed_integers" "addition_of_fixed_integer" Global;
    FixedIntegersSubtractionOfFixedInteger: "fixed_integers" "subtraction_of_fixed_integer" Global;
    FixedIntegersMultiplicationOfFixedInteger: "fixed_integers" "multiplication_of_fixed_integer" Global;
    FixedIntegersDivisionOfFixedInteger: "fixed_integers" "division_of_fixed_integer" Global;
    FixedIntegersRemainderOfFixedInteger: "fixed_integers" "remainder_of_fixed_integer" Global;
    ///
    /// The instances the table gives at the float types, each a function of
    /// the precision.
    FloatsAdditionOfFloat: "floats" "addition_of_float" Global;
    FloatsSubtractionOfFloat: "floats" "subtraction_of_float" Global;
    FloatsMultiplicationOfFloat: "floats" "multiplication_of_float" Global;
    FloatsDivisionOfFloat: "floats" "division_of_float" Global;
    ///
    /// The entries of `decide` at `Natural`, `Integer` and `Part`: ghost
    /// functions by recursion, each of the binders `a` and `b` (`lang.md`
    /// 2.12).
    PreludeDecideNaturalLess: "prelude" "decide_natural_less" Global;
    PreludeDecideNaturalLessOrEqual: "prelude" "decide_natural_less_or_equal" Global;
    PreludeDecideIntegerLess: "prelude" "decide_integer_less" Global;
    PreludeDecideIntegerLessOrEqual: "prelude" "decide_integer_less_or_equal" Global;
    MemoryDecidePartEqual: "memory" "decide_part_equal" Global;
    MemoryDecidePartLess: "memory" "decide_part_less" Global;
    MemoryDecidePartLessOrEqual: "memory" "decide_part_less_or_equal" Global;
    ///
    /// The functions of the prelude that read an instance of their trait,
    /// one for each operation. Where the table fills the instance, each is
    /// the operation itself, and writing it so is LUS2046 (`lang.md` 2.12).
    PreludeLess: "prelude" "Less" Global;
    PreludeLessOrEqual: "prelude" "LessOrEqual" Global;
    PreludeSum: "prelude" "sum" Global;
    PreludeDifference: "prelude" "difference" Global;
    PreludeProduct: "prelude" "product" Global;
    PreludeQuotientOf: "prelude" "quotient" Global;
    PreludeRemainderOf: "prelude" "remainder" Global;
    PreludeMinimum: "prelude" "minimum" Global;
    PreludeMaximum: "prelude" "maximum" Global;
    ///
    /// `natural_minimum` and `natural_maximum` of the prelude, which 3.1
    /// reads the value of `fixed_integer_minimum` and
    /// `fixed_integer_maximum` as at an unsigned type.
    PreludeNaturalMinimum: "prelude" "natural_minimum" Global;
    PreludeNaturalMaximum: "prelude" "natural_maximum" Global;
    ///
    /// `decided_is_double_negation` of the prelude: `P` from a decision of
    /// `P` and a proof of `Not(Not(P))`. A hole of a proposition of the
    /// table of `decide` with its double negation in scope is decided by
    /// it (`lang.md` 2.12, 3.1).
    PreludeDecidedIsDoubleNegation: "prelude" "decided_is_double_negation" Global;
}

impl Known {
    /// How many names the table has.
    pub const COUNT: usize = Known::ALL.len();

    /// The constructors of `Width` of `fixed_integers.lus`, in the order of
    /// [`Width::ALL`](crate::integer::Width::ALL).
    pub const WIDTHS: [Known; 4] = [
        Known::FixedIntegersWidthBits8,
        Known::FixedIntegersWidthBits16,
        Known::FixedIntegersWidthBits32,
        Known::FixedIntegersWidthBits64,
    ];

    /// The externs of the operators of `lang.md` 2.12, in the order of the
    /// operators of [`Operation::ALL`](crate::integer::Operation::ALL).
    pub const OPERATIONS: [Known; 14] = [
        Known::FixedIntegersFixedIntegerSum,
        Known::FixedIntegersFixedIntegerDifference,
        Known::FixedIntegersFixedIntegerProduct,
        Known::FixedIntegersFixedIntegerQuotient,
        Known::FixedIntegersFixedIntegerRemainder,
        Known::FixedIntegersAnd,
        Known::FixedIntegersOr,
        Known::FixedIntegersXor,
        Known::FixedIntegersShiftLeft,
        Known::FixedIntegersShiftRight,
        Known::FixedIntegersDecideFixedIntegerLess,
        Known::FixedIntegersDecideFixedIntegerLessOrEqual,
        Known::FixedIntegersDecideFixedIntegerEqual,
        Known::FixedIntegersDecideFixedIntegerNotEqual,
    ];

    /// The wrapping externs of `lang.md` 2.11: `wrapping_sum`, `wrapping_difference` and
    /// `wrapping_product`.
    pub const WRAPPING: [Known; 3] = [
        Known::FixedIntegersWrappingSum,
        Known::FixedIntegersWrappingDifference,
        Known::FixedIntegersWrappingProduct,
    ];

    /// The operations of `lang.md` 2.11 that a program calls by name and
    /// that are none of the forms above, in the order of
    /// [`Named::ALL`](crate::integer::Named::ALL).
    pub const NAMED: [Known; 13] = [
        Known::FixedIntegersNot,
        Known::FixedIntegersCountOnes,
        Known::FixedIntegersCountLeadingZeros,
        Known::FixedIntegersCountTrailingZeros,
        Known::FixedIntegersSwapBytes,
        Known::FixedIntegersReverseBits,
        Known::FixedIntegersFixedIntegerMinimum,
        Known::FixedIntegersFixedIntegerMaximum,
        Known::FixedIntegersRotateLeft,
        Known::FixedIntegersRotateRight,
        Known::FixedIntegersWideProduct,
        Known::FixedIntegersSumWithCarry,
        Known::FixedIntegersDifferenceWithBorrow,
    ];

    /// The constructors of `Precision` of `floats.lus`, in the order of
    /// [`Precision::ALL`](crate::float::Precision::ALL).
    pub const PRECISIONS: [Known; 2] = [Known::FloatsPrecisionSingle, Known::FloatsPrecisionDouble];

    /// The operations of `floats.lus` that run, in the order of
    /// [`FloatOp::ALL`](crate::float::FloatOp::ALL).
    pub const FLOATS: [Known; 23] = [
        Known::FloatsToBits,
        Known::FloatsFromBits,
        Known::FloatsNegation,
        Known::FloatsAbsolute,
        Known::FloatsCopySign,
        Known::FloatsIsNegative,
        Known::FloatsIsNan,
        Known::FloatsIsInfinite,
        Known::FloatsIsZero,
        Known::FloatsIsSubnormal,
        Known::FloatsDecideBefore,
        Known::FloatsDecideBeforeOrSame,
        Known::FloatsDecideSame,
        Known::FloatsDecideNotSame,
        Known::FloatsToInteger,
        Known::FloatsFromInteger,
        Known::FloatsFloatSum,
        Known::FloatsFloatDifference,
        Known::FloatsFloatProduct,
        Known::FloatsFloatQuotient,
        Known::FloatsSquareRoot,
        Known::FloatsFusedMultiplyAdd,
        Known::FloatsToPrecision,
    ];

    /// The constructors of `Lanes` of `simd.lus`, from `X2` to `X64`.
    pub const LANES: [Known; 6] = [
        Known::SimdLanesX2,
        Known::SimdLanesX4,
        Known::SimdLanesX8,
        Known::SimdLanesX16,
        Known::SimdLanesX32,
        Known::SimdLanesX64,
    ];

    /// The operations of `simd.lus` that run, each one instruction or
    /// intrinsic of LLVM on a vector type.
    pub const SIMD: [Known; 35] = [
        Known::SimdSplat,
        Known::SimdExtract,
        Known::SimdInsert,
        Known::SimdShuffle,
        Known::SimdWrappingSum,
        Known::SimdWrappingDifference,
        Known::SimdWrappingProduct,
        Known::SimdLanesMinimum,
        Known::SimdLanesMaximum,
        Known::SimdAnd,
        Known::SimdOr,
        Known::SimdXor,
        Known::SimdNot,
        Known::SimdShiftLeft,
        Known::SimdShiftRight,
        Known::SimdRotateLeft,
        Known::SimdRotateRight,
        Known::SimdCountOnes,
        Known::SimdCountLeadingZeros,
        Known::SimdCountTrailingZeros,
        Known::SimdSwapBytes,
        Known::SimdReverseBits,
        Known::SimdLanesLess,
        Known::SimdLanesEqual,
        Known::SimdSelect,
        Known::SimdReduceSum,
        Known::SimdReduceAnd,
        Known::SimdReduceOr,
        Known::SimdReduceXor,
        Known::SimdReduceMinimum,
        Known::SimdReduceMaximum,
        Known::SimdLoadLanes,
        Known::SimdLoadLanesAligned,
        Known::SimdStoreLanes,
        Known::SimdStoreLanesAligned,
    ];

    /// The checked externs of `lang.md` 2.11, `checked_sum` to
    /// `checked_shift_right`.
    pub const CHECKED: [Known; 7] = [
        Known::FixedIntegersCheckedSum,
        Known::FixedIntegersCheckedDifference,
        Known::FixedIntegersCheckedProduct,
        Known::FixedIntegersCheckedQuotient,
        Known::FixedIntegersCheckedRemainder,
        Known::FixedIntegersCheckedShiftLeft,
        Known::FixedIntegersCheckedShiftRight,
    ];

    /// The conversions of `lang.md` 2.11: `convert`, `checked_convert` and
    /// `wrapping_convert`.
    pub const CONVERSIONS: [Known; 3] = [
        Known::FixedIntegersConvert,
        Known::FixedIntegersCheckedConvert,
        Known::FixedIntegersWrappingConvert,
    ];

    /// The atomic instructions of `lang.md` 4.10 over a `Cell` and a
    /// `RiseCell`, and the fence: each takes an order.
    pub const INSTRUCTIONS: [Known; 7] = [
        Known::AtomicLoad,
        Known::AtomicStore,
        Known::AtomicCompareExchange,
        Known::AtomicReadModifyWrite,
        Known::AtomicFence,
        Known::AtomicRiseLoad,
        Known::AtomicRiseStore,
    ];

    /// The sequential atomic instructions of `lang.md` 4.10, in the order of
    /// [`Known::INSTRUCTIONS`].
    pub const SEQUENTIAL_INSTRUCTIONS: [Known; 4] = [
        Known::AtomicSequentialLoad,
        Known::AtomicSequentialStore,
        Known::AtomicSequentialCompareExchange,
        Known::AtomicSequentialReadModifyWrite,
    ];

    /// The constructors of `Layout` of the prelude (`lang.md` 3.5).
    pub const LAYOUTS: [Known; 12] = [
        Known::PreludeLayoutScalar,
        Known::PreludeLayoutArray,
        Known::PreludeLayoutUnaligned,
        Known::PreludeLayoutRecord,
        Known::PreludeLayoutField,
        Known::PreludeLayoutErased,
        Known::PreludeLayoutEnd,
        Known::PreludeLayoutTagged,
        Known::PreludeLayoutUntagged,
        Known::PreludeLayoutChoice,
        Known::PreludeLayoutLast,
        Known::PreludeLayoutNiche,
    ];

    /// The constructors of `Scalar` of the prelude (`lang.md` 3.5).
    pub const SCALARS: [Known; 4] = [
        Known::PreludeScalarNumber,
        Known::PreludeScalarByte,
        Known::PreludeScalarAddress,
        Known::PreludeScalarCode,
    ];

    /// The lemmas of the prelude that the proofs of `Filled` are made of
    /// (`lang.md` 3.1).
    pub const FILLED_STEPS: [Known; 10] = [
        Known::PreludeValueWithoutArrayIsFilled,
        Known::PreludeTypeWithoutArrayIsSolid,
        Known::PreludePrependKeepsCellsFilled,
        Known::PreludeAppendKeepsCellsFilled,
        Known::PreludeContentsOfSolidTypeAreFilled,
        Known::PreludeReplicateOfFilledIsFilled,
        Known::PreludeTakeKeepsCellsFilled,
        Known::PreludeDropKeepsCellsFilled,
        Known::PreludeUpdateWithFilledKeepsCellsFilled,
        Known::PreludeHasArray,
    ];

    /// The constructors of `Option` of the prelude, `None` and `Some`.
    pub const OPTIONS: [Known; 2] = [Known::PreludeOptionNone, Known::PreludeOptionSome];

    /// The constructors of `Result` of the prelude, `Ok` and `Error`.
    pub const RESULTS: [Known; 2] = [Known::PreludeResultOk, Known::PreludeResultError];

    /// The names of `bytes.lus` that the proofs of `Valid` are made of
    /// (`lang.md` 3.5).
    pub const VALID_STEPS: [Known; 14] = [
        Known::BytesFromNumbers,
        Known::BytesAddressAs,
        Known::BytesNumbersReadAsInteger,
        Known::BytesNumbersAtReadAsInteger,
        Known::BytesPiecesOfRetypedAddressAreSame,
        Known::BytesRetypedAddressIsBounded,
        Known::BytesRetypedSmallerAddressKeepsBound,
        Known::BytesBounded,
        Known::BytesBoundedScalar,
        Known::BytesLengthOfBytesIsSize,
        Known::BytesToBytesReadsBack,
        Known::BytesNumberAt,
        Known::BytesNumberAtReadsAsByte,
        Known::BytesReadAndPaddedBytesAreToBytes,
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
            | Known::LogicalOwn
            | Known::MemoryAllocation
            | Known::AtomicCell
            | Known::AtomicSequentialCell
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

lus_image::image_enum!(Found { 0 = Global(a0), 1 = Type(a0), 2 = Ctor(a0) });

/// What the operands of a function or a claim an operator stands for are
/// (`lang.md` 2.12).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OperandsOf {
    /// Two `Natural`.
    Natural,
    /// Two `Integer`.
    Integer,
    /// Two values of one integer type, after its keys.
    Machine,
    /// Two floats of one type, after its precision.
    Float,
    /// Two parts.
    Part,
    /// Two values of any one type, after it.
    Any,
}

/// Where the two operands of a call an operator stands for are among its
/// arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operands {
    /// After this many arguments; a proof the operator owes follows them.
    At(usize),
    /// The last two, after the type or the keys.
    Last,
}

/// A function or a claim of the library an operator stands for.
#[derive(Clone, Copy, Debug)]
pub struct OperatorRow {
    /// The function or the claim.
    pub known: Known,
    /// The operator.
    pub op: BinOp,
    /// What its operands are.
    pub of: OperandsOf,
    /// Where its operands are.
    pub operands: Operands,
    /// Whether the operator is its one spelling, so a call of it by name is
    /// LUS2046 (`lang.md` 2.12). `part_sum` and `part_product` are written
    /// by name too.
    pub spelled: bool,
}

/// One row of [`OPERATORS`].
const fn row(known: Known, op: BinOp, of: OperandsOf, operands: Operands) -> OperatorRow {
    OperatorRow {
        known,
        op,
        of,
        operands,
        spelled: true,
    }
}

/// The functions and the claims each operator stands for, by what its
/// operands are (`lang.md` 2.12). `>` and `>=` are `<` and `<=` with their
/// operands swapped, and `!=` is `Not` of `==`. Each number's own definitions
/// are named only so the checker finds them; a message writes the operator
/// in their place.
pub const OPERATORS: [OperatorRow; 25] = {
    use BinOp::{Add, Div, EqEq, Le, Lt, Mul, Ne, Rem, Sub};
    use Operands::{At, Last};
    use OperandsOf::{Any, Float, Integer, Machine, Natural, Part};
    [
        row(Known::PreludeNaturalSum, Add, Natural, At(0)),
        row(Known::PreludeIntegerSum, Add, Integer, At(0)),
        row(Known::PreludeNaturalDifference, Sub, Natural, At(0)),
        row(Known::PreludeIntegerDifference, Sub, Integer, At(0)),
        row(Known::PreludeNaturalProduct, Mul, Natural, At(0)),
        row(Known::PreludeIntegerProduct, Mul, Integer, At(0)),
        row(Known::PreludeNaturalQuotient, Div, Natural, At(0)),
        row(Known::PreludeIntegerQuotient, Div, Integer, At(0)),
        row(Known::PreludeNaturalRemainder, Rem, Natural, At(0)),
        row(Known::PreludeIntegerRemainder, Rem, Integer, At(0)),
        row(Known::PreludeNaturalLess, Lt, Natural, At(0)),
        row(Known::PreludeIntegerLess, Lt, Integer, At(0)),
        row(Known::PreludeNaturalLessOrEqual, Le, Natural, At(0)),
        row(Known::PreludeIntegerLessOrEqual, Le, Integer, At(0)),
        row(Known::FixedIntegersFixedIntegerLess, Lt, Machine, Last),
        row(
            Known::FixedIntegersFixedIntegerLessOrEqual,
            Le,
            Machine,
            Last,
        ),
        row(Known::FloatsBefore, Lt, Float, Last),
        row(Known::FloatsBeforeOrSame, Le, Float, Last),
        row(Known::FloatsSame, EqEq, Float, Last),
        row(Known::MemoryPartLess, Lt, Part, Last),
        row(Known::MemoryPartLessOrEqual, Le, Part, Last),
        OperatorRow {
            spelled: false,
            ..row(Known::MemoryPartSum, Add, Part, At(0))
        },
        OperatorRow {
            spelled: false,
            ..row(Known::MemoryPartProduct, Mul, Part, At(0))
        },
        row(Known::PreludeEqual, EqEq, Any, Last),
        // `Not(Equal(a, b))` is `a != b`: its one argument is the equation.
        row(Known::PreludeNot, Ne, Any, At(0)),
    ]
};

/// The function or the claim `op` stands for on operands of `of`, where
/// there is one.
///
/// # Cost
///
/// A scan of [`OPERATORS`].
pub fn operator_known(op: BinOp, of: OperandsOf) -> Option<Known> {
    OPERATORS
        .iter()
        .find(|row| row.op == op && row.of == of)
        .map(|row| row.known)
}

/// The functions of the prelude that read an instance of the trait of their
/// operation, with the operator each is where the table fills the instance
/// (`lang.md` 2.12, 4.7), and the field of the trait that is the operation.
pub const TRAIT_OPERATORS: [(Known, Option<BinOp>, &str); 9] = [
    (Known::PreludeLess, Some(BinOp::Lt), "Less"),
    (Known::PreludeLessOrEqual, Some(BinOp::Le), "LessOrEqual"),
    (Known::PreludeSum, Some(BinOp::Add), "sum"),
    (Known::PreludeDifference, Some(BinOp::Sub), "difference"),
    (Known::PreludeProduct, Some(BinOp::Mul), "product"),
    (Known::PreludeQuotientOf, Some(BinOp::Div), "quotient"),
    (Known::PreludeRemainderOf, Some(BinOp::Rem), "remainder"),
    (Known::PreludeMinimum, None, "minimum"),
    (Known::PreludeMaximum, None, "maximum"),
];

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
        builtins.clear(Known::PreludeNatural);
        for (at, known) in Known::ALL.iter().enumerate() {
            let wanted = (*known != Known::PreludeNatural).then(|| found_at(at, *known));
            assert_eq!(builtins.found(*known), wanted, "{known:?}");
        }
    }

    /// A group is read by `globals` or by `constructors`, which see only names of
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
        assert_eq!(
            Known::of("memory", "deallocate"),
            Some(Known::MemoryDeallocate)
        );
        assert_eq!(
            Known::of("memory", "Allocation"),
            Some(Known::MemoryAllocation)
        );
        assert_eq!(Known::of("memory", "allocate"), Some(Known::MemoryAllocate));
        assert_eq!(Known::of("app.memory", "deallocate"), None);
        assert_eq!(Known::of("prelude", "Zero"), None);
        let nat: Vec<Known> = Known::PreludeNatural.ctors_of().collect();
        assert_eq!(
            nat,
            [Known::PreludeNaturalZero, Known::PreludeNaturalSuccessor]
        );
    }

    /// The words of a name, each with its first letter capitalised:
    /// `fixed_integers` is `FixedIntegers`, `Bits8` stays `Bits8`.
    fn camel(name: &str) -> String {
        name.split('_')
            .filter(|word| !word.is_empty())
            .map(|word| {
                let mut letters = word.chars();
                letters.next().map_or(String::new(), |first| {
                    first.to_uppercase().chain(letters).collect()
                })
            })
            .collect()
    }

    /// A variant spells the Luminus name it stands for, so a search for the
    /// name finds it: the module and the name, with the type between them
    /// for a constructor. A lower-case name spelled as a capitalised name of
    /// its module is, `layout` beside `Layout`, ends in `Of`.
    #[test]
    fn every_known_spells_its_luminus_name() {
        let mut wrong = Vec::new();
        for &known in Known::ALL {
            let module = camel(known.module());
            let mut spelled = match known.kind() {
                Kind::Ctor(of) => format!("{module}{}{}", camel(of.name()), camel(known.name())),
                Kind::Global | Kind::Type => format!("{module}{}", camel(known.name())),
            };
            let lower = known.name().starts_with(|c: char| c.is_lowercase());
            let twin = Known::ALL.iter().any(|other| {
                other.module() == known.module()
                    && other.name() != known.name()
                    && other.name().starts_with(|c: char| c.is_uppercase())
                    && camel(other.name()) == camel(known.name())
            });
            if lower && twin && !matches!(known.kind(), Kind::Ctor(_)) {
                spelled.push_str("Of");
            }
            if format!("{known:?}") != spelled {
                wrong.push(format!(
                    "{known:?} stands for `{}`: write {spelled}",
                    known.name()
                ));
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
