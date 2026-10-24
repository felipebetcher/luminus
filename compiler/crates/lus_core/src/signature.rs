//! What the core knows about top-level things. The elaborator
//! fills it as it goes; evaluation only reads it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use crate::class::ClassFormula;
use crate::error::CoreError;
use crate::ids::TypeConId;
use crate::ids::{Class, CtorId, DecidedId, GlobalId, LevelId, Name, TelescopeId, TermId};
use crate::integer::Operation;
use crate::library::{Found, Known, fill};
use crate::store::TermStore;
use crate::term::{Range, Term, Unfold};

/// How many globals deep a height is read before a deeper one counts as
/// `0`: a bound on the walk, which only orders what conversion unfolds.
const HEIGHT_DEPTH: usize = 256;

/// What kind of top-level thing a global is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum GlobalKind {
    /// A definition written in Luminus.
    Def,
    /// A declaration: a name with a type and no body. Whether it produces
    /// code is the class of its type, and whether a declared type has a size
    /// is the backend's table (`lang.md` 2.2).
    Extern,
}

/// A definition or a declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GlobalDecl {
    /// The name, for printing only.
    pub name: Name,
    /// Its type, closed.
    pub ty: TermId,
    /// Its body. `None` for an `extern`, or a forward declaration whose
    /// definition has not come yet.
    pub body: Option<TermId>,
    /// `Opaque` for what may not end.
    pub unfold: Unfold,
    /// Which of the two it is.
    pub kind: GlobalKind,
}

/// A cell of static memory (`lang.md` 2.2): what the definition that made it
/// gave `memory.static`. The cell itself is a declared value of type
/// `Ref(T)`, a name with no body, since its address is a new one that only
/// its type speaks of (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StaticCell {
    /// `T`, the type of what the cell holds, closed.
    pub ty: TermId,
    /// The value the cell holds when the program starts, closed: a value
    /// form of `T`, or a `const` with the value form it computes to.
    pub value: TermId,
    /// The access to the cell, a declared value no name of a program
    /// reaches: it is in scope in `main` from its first statement
    /// (`lang.md` 4.2).
    pub access: GlobalId,
}

/// An inductive type former.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TypeConDecl {
    /// The name, for printing only.
    pub name: Name,
    /// The parameters: the same variable in every constructor's result.
    pub params: TelescopeId,
    /// The indices, under the parameters.
    pub indices: TelescopeId,
    /// The universe level of the type.
    pub level: LevelId,
    /// The class written in front of `type`, when one was. With none, the
    /// class comes from the fields of the constructors (`lang.md` 2.4).
    pub class: Option<Class>,
    /// Its constructors, in declaration order. `add_ctor` fills this.
    pub ctors: Vec<CtorId>,
}

/// One constructor of one type former.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CtorDecl {
    /// The name, for printing only.
    pub name: Name,
    /// The type it belongs to.
    pub type_con: TypeConId,
    /// Its fields, under the parameters of the type.
    pub fields: TelescopeId,
    /// The indices of its result, under the parameters and the fields.
    pub result_indices: Range<TermId>,
    /// Its position in the type. `add_ctor` sets this from the position, so a
    /// caller need not count.
    pub number: u32,
    /// Where it is visible: everywhere, or in the module of its type only
    /// (`lang.md` 2.9). A value is taken apart, and its access cut and
    /// mended, only where its constructor is visible (`lang.md` 2.10, 4.1).
    pub visible: Visible,
}

/// Where a constructor is visible (`lang.md` 2.9).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Visible {
    /// In every module: the type and the constructor are `pub`.
    #[default]
    Everywhere,
    /// In this module only, by its number in the run: the one that defines
    /// the type.
    Module(u32),
}

impl Visible {
    /// Whether a definition of the module `here` sees it. A definition the
    /// run gives no module sees every constructor.
    pub fn from(self, here: Option<u32>) -> bool {
        match (self, here) {
            (Visible::Everywhere, _) | (_, None) => true,
            (Visible::Module(module), Some(here)) => module == here,
        }
    }
}

/// The names the checker treats specially (`lang.md` 2.11). Each one is set
/// when the file of `std/` that the table of `library.rs` names declares it.
/// When one is not set, none of the rules that need it fire.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Builtins {
    /// `Nat` of the prelude.
    pub nat: Option<TypeConId>,
    /// Its `zero` constructor.
    pub zero: Option<CtorId>,
    /// Its `succ` constructor.
    pub succ: Option<CtorId>,
    /// `add` of the prelude.
    pub add: Option<GlobalId>,
    /// `sub` of the prelude, which truncates at zero.
    pub sub: Option<GlobalId>,
    /// `half` of the prelude.
    pub half: Option<GlobalId>,
    /// `pow2` of the prelude, which a closed width makes a closed number
    /// (`lang.md` 2.11).
    pub pow2: Option<GlobalId>,
    /// `mul`, `div` and `rem` of the prelude, which compute in binary on
    /// closed numbers as `add` does (`lang.md` 2.11).
    pub mul: Option<GlobalId>,
    /// `div` of the prelude: the quotient rounded down, and zero by zero.
    pub div: Option<GlobalId>,
    /// `rem` of the prelude: the remainder, and the dividend by zero.
    pub rem: Option<GlobalId>,
    /// `bitwise` of the prelude, the operation its `Bitwise` names on the
    /// low bits of two numbers (`lang.md` 2.11).
    pub bitwise: Option<GlobalId>,
    /// `int_diff` of the prelude, the difference of two `Nat` as an `Int`:
    /// the one function of `Int` that counts, which every other is written
    /// with (`lang.md` 2.11).
    pub int_diff: Option<GlobalId>,
    /// The name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3 and 2.13): a tuple type is one when its last field has
    /// this name.
    pub some_value: Option<Name>,
    /// `Integer` of `machine.lus`, the one declared former of the integer
    /// types: injective, as every declared former is (`lang.md` 2.11 and
    /// 3.4).
    pub integer: Option<GlobalId>,
    /// `Sign` of `machine.lus`, the type of the first key of `Integer`.
    pub sign: Option<TypeConId>,
    /// Its `.Unsigned` constructor.
    pub unsigned: Option<CtorId>,
    /// Its `.Signed` constructor.
    pub signed: Option<CtorId>,
    /// `Width` of `machine.lus`, the type of the second key of `Integer`.
    pub width: Option<TypeConId>,
    /// Its constructors `.W8`, `.W16`, `.W32` and `.W64`, in that order.
    pub widths: [Option<CtorId>; 4],
    /// `Int` of the prelude, the integers of specification (`lang.md` 2.11).
    pub int: Option<TypeConId>,
    /// Its `.NonNeg` constructor, of a `Nat`.
    pub non_neg: Option<CtorId>,
    /// Its `.Neg` constructor, of the `Nat` before the distance to zero:
    /// `.Neg(pred)` is `-(pred + 1)`.
    pub neg: Option<CtorId>,
    /// `nat` of `machine.lus`, the value of an integer of an unsigned type
    /// as a `Nat`. Where the library declares the integer types by their
    /// keys it takes the width first (`lang.md` 2.11).
    pub nat_of_u64: Option<GlobalId>,
    /// `nat_op` of `machine.lus`, what an operation of arithmetic computes
    /// of two `Nat`: the function its `op` names (`lang.md` 2.11).
    pub nat_op: Option<GlobalId>,
    /// `int` of `machine.lus`, the value of an integer of either sign as an
    /// `Int` (`lang.md` 2.11).
    pub int_of: Option<GlobalId>,
    /// `int_op` of `machine.lus`, what an operation of arithmetic computes
    /// of two `Int`: the function its `op` names (`lang.md` 2.11).
    pub int_op: Option<GlobalId>,
    /// `int_neg` of the prelude.
    pub int_neg: Option<GlobalId>,
    /// `int_add` of the prelude.
    pub int_add: Option<GlobalId>,
    /// `int_sub` of the prelude, which is not truncated.
    pub int_sub: Option<GlobalId>,
    /// `int_mul` of the prelude.
    pub int_mul: Option<GlobalId>,
    /// `int_div` of the prelude, the quotient rounded towards zero.
    pub int_div: Option<GlobalId>,
    /// `int_rem` of the prelude, the remainder that goes with `int_div`.
    pub int_rem: Option<GlobalId>,
    /// `int_floor` of the prelude, the quotient by a `Nat` rounded down.
    pub int_floor: Option<GlobalId>,
    /// `int_mod` of the prelude, the remainder that goes with `int_floor`,
    /// a `Nat`.
    pub int_mod: Option<GlobalId>,
    /// `IntLe` of the prelude, the order of `Int`.
    pub int_le: Option<GlobalId>,
    /// `IntLt` of the prelude, the strict order of `Int`.
    pub int_lt: Option<GlobalId>,
    /// The externs of `machine.lus` the operators stand for, each declared
    /// once for the eight types, in the order of `Operation::ALL`
    /// (`lang.md` 2.12).
    pub operations: [Option<GlobalId>; 12],
    /// The wrapping forms of `machine.lus`, which give the value modulo
    /// `pow2` of the width: `add_wrap`, `sub_wrap` and `mul_wrap`, in that
    /// order (`lang.md` 2.11).
    pub wrapping: [Option<GlobalId>; 3],
    /// The checked forms of `machine.lus`, which decide when the program
    /// runs what their operator owes: `add_checked`, `sub_checked`,
    /// `mul_checked`, `div_checked`, `rem_checked`, `shl_checked` and
    /// `shr_checked`, in that order (`lang.md` 2.11).
    pub checked: [Option<GlobalId>; 7],
    /// The conversions of `machine.lus`: `convert`, `convert_checked` and
    /// `convert_wrap`, in that order (`lang.md` 2.11).
    pub conversions: [Option<GlobalId>; 3],
    /// `eq_ref` of `memory.lus`, what `a == b` stands for on two addresses
    /// (`lang.md` 2.12).
    pub eq_ref: Option<GlobalId>,
    /// The proofs the equations of the machine externs give on literals,
    /// which no term of the program holds (`lang.md` 2.15).
    pub equations: Equations,
    /// `Acc` of the prelude, the type of a fuel (`lang.md` 2.8).
    pub acc_type: Option<TypeConId>,
    /// Its `acc` constructor, which a loop body takes apart to reach `below`.
    pub acc: Option<CtorId>,
    /// `wf_nat` of the prelude, the first fuel of one measure.
    pub wf_nat: Option<GlobalId>,
    /// `Str` of `effects.lus`, the type of a string literal.
    pub str_type: Option<GlobalId>,
    /// The token `main` takes and gives back (`lang.md` 5).
    pub host: Option<GlobalId>,
    /// `Unit` of the prelude, the type of what gives no value.
    pub unit: Option<TypeConId>,
    /// `Objective` of the prelude, which says that a type does not depend
    /// on what a thread has seen (`lang.md` 3.8).
    pub objective: Option<GlobalId>,
    /// `NoMask` of the prelude, which says that a type mentions no `Mask`,
    /// `RootMask`, `Above` or `Opened` (`lang.md` 4.8).
    pub no_mask: Option<GlobalId>,
    /// `depth` of the prelude, the largest bound of a `Mask` a type reaches
    /// (`lang.md` 3.6).
    pub depth: Option<GlobalId>,
    /// `Mask` of `invariant.lus`, the right of a thread to open the
    /// invariants below a bound (`lang.md` 4.8).
    pub mask: Option<GlobalId>,
    /// `RootMask` of `invariant.lus`, where the `Mask` of a thread comes
    /// from (`lang.md` 4.8).
    pub root_mask: Option<GlobalId>,
    /// `Above` of `invariant.lus`, what is left of a `RootMask` while its
    /// `Mask` is out.
    pub above: Option<GlobalId>,
    /// `first` of `invariant.lus`, the thread that runs `main`.
    pub first: Option<GlobalId>,
    /// The `RootMask` of the first thread, which no name of a program
    /// reaches: it is in scope in `main` from its first statement, and
    /// `main` may leave it (`lang.md` 4.2 and 4.8).
    pub first_root: Option<GlobalId>,
    /// `static` of `memory.lus`, which makes a cell of static memory as the
    /// value of a definition at the top level (`lang.md` 2.2 and 2.15).
    pub static_cell: Option<GlobalId>,
    /// `checker_heap` of `memory.lus`, which gives the `Heap` of the
    /// checker's memory (`lang.md` 2.15).
    pub checker_heap: Option<GlobalId>,
    /// `close_checker_heap` of `memory.lus`, which takes it back.
    pub close_checker_heap: Option<GlobalId>,
    /// `Thread` of `threads.lus`, the handle of a thread: one word, the
    /// address of the block of the thread (`lang.md` section 5).
    pub thread: Option<GlobalId>,
    /// `Invariant` of `invariant.lus`, the fact of an invariant.
    pub invariant: Option<GlobalId>,
    /// `Opened` of `invariant.lus`, what `open` gives and `close` takes:
    /// while one of an `.Atomic` or a `.Sequential` invariant is held, at
    /// most one atomic instruction runs (`lang.md` 4.8).
    pub opened: Option<GlobalId>,
    /// `Kind` of `invariant.lus`, the kind of an invariant.
    pub kind: Option<TypeConId>,
    /// Its `Atomic` constructor.
    pub kind_atomic: Option<CtorId>,
    /// Its `Sequential` constructor.
    pub kind_sequential: Option<CtorId>,
    /// The functions of `atomic.lus` that are one instruction of the target
    /// each (`lang.md` 4.10): `load`, `store`, `compare_exchange`,
    /// `fetch_add`, `fetch_sub` and `fence`, in that order.
    pub instructions: [Option<GlobalId>; 6],
    /// The instructions over a sequential cell (`lang.md` 4.10): `seq_load`,
    /// `seq_store`, `seq_compare_exchange`, `seq_fetch_add` and
    /// `seq_fetch_sub`, in that order. Each is one instruction of the target
    /// too, and its first argument is the address of its cell.
    pub sequential_instructions: [Option<GlobalId>; 5],
    /// `Order` of `atomic.lus`, the memory order an instruction takes as a
    /// key (`lang.md` 4.10).
    pub order: Option<TypeConId>,
    /// Its `Relaxed` constructor.
    pub relaxed: Option<CtorId>,
    /// Its `Acquire` constructor.
    pub acquire: Option<CtorId>,
    /// Its `Release` constructor.
    pub release: Option<CtorId>,
    /// Its `AcquireRelease` constructor.
    pub acquire_release: Option<CtorId>,
    /// Its `Sequential` constructor.
    pub sequential: Option<CtorId>,
    /// `resolve` of `prophecy.lus`, which runs and compiles to nothing
    /// (`lang.md` 4.8).
    pub resolve: Option<GlobalId>,
    /// `Trade` of `trade.lus`, which records a bound as a `Mask` does.
    pub trade: Option<GlobalId>,
    /// `At` of `atomic.lus`: a type as a thread that has seen a view holds
    /// it, which is objective whatever the type is.
    pub at: Option<GlobalId>,
    /// `Content` of the prelude, what one cell holds.
    pub content: Option<TypeConId>,
    /// `contents` of the prelude, which reads a list of values as a list of
    /// full contents.
    pub contents: Option<GlobalId>,
    /// `array_len` of `memory.lus`, the length of the content of an array.
    pub array_len: Option<GlobalId>,
    /// `Le` of the prelude, a `type`.
    pub le: Option<TypeConId>,
    /// `Lt` of the prelude, a function that gives `Le(succ(m), n)`.
    pub lt: Option<GlobalId>,
    /// `Eq` of the prelude, a `type`.
    pub eq: Option<TypeConId>,
    /// `sym` of the prelude, which reads an equality the other way round.
    pub sym: Option<GlobalId>,
    /// `trans` of the prelude, which joins two equalities.
    pub trans: Option<GlobalId>,
    /// `cong` of the prelude, which applies a function to both sides
    /// (`lang.md` 3.2).
    pub cong: Option<GlobalId>,
    /// `cast` of the prelude, which transports a value along an equality
    /// (`lang.md` 3.4).
    pub cast: Option<GlobalId>,
    /// `cong_with` of the prelude: `cong` over a function that takes what
    /// it would capture as its first binder (`lang.md` 2.5).
    pub cong_with: Option<GlobalId>,
    /// `cast_with` of the prelude: `cast` under a family that takes what it
    /// would capture as its first binder (`lang.md` 2.5).
    pub cast_with: Option<GlobalId>,
    /// `nat_inj` of `machine.lus`, which reads an equality of two `u64` from
    /// the equality of their numbers: what `Not(Eq(u64, a, b))` means to
    /// decided arithmetic (`lang.md` 3.1).
    pub nat_inj: Option<GlobalId>,
    /// `int_inj` of `machine.lus`, the same for two integers of a signed
    /// type, from the equality of their values as `Int`.
    pub int_inj: Option<GlobalId>,
    /// `Not` of the prelude, a function that gives a function type.
    pub not: Option<GlobalId>,
    /// `Empty` of the prelude, the one goal form with no atom: what a hole of
    /// it decides is that the hypotheses contradict each other (`lang.md`
    /// 3.1).
    pub empty: Option<TypeConId>,
    /// `Lex` of the prelude, a `type`.
    pub lex: Option<TypeConId>,
    /// `Lex.LexFirst`: the first measure goes down.
    pub lex_first: Option<CtorId>,
    /// `Lex.LexSecond`: the first measure stays and the second goes down.
    pub lex_second: Option<CtorId>,
    /// `NoSize` of the prelude, a declared type former.
    pub no_size: Option<GlobalId>,
    /// `.Uninit`, the constructor of an empty cell, of `Content`.
    pub uninit: Option<CtorId>,
    /// `.Init`, the constructor of a full cell, of `Content`. A value where a
    /// `Content` is expected is its `.Init`.
    pub init: Option<CtorId>,
    /// `Array` of the prelude, the `extern` former of the type of `n` values of
    /// a `T` (`lang.md` 2.10).
    pub array: Option<GlobalId>,
    /// `List` of the prelude, what `[a, b]` is in an erased position.
    pub list: Option<TypeConId>,
    /// Its `Nil` constructor.
    pub nil: Option<CtorId>,
    /// Its `Cons` constructor.
    pub cons: Option<CtorId>,
    /// `content_at` of the prelude, which reads one cell of the content of an
    /// array.
    pub content_at: Option<GlobalId>,
    /// `update` of the prelude, which writes one cell of the content of an
    /// array.
    pub update: Option<GlobalId>,
    /// `take` of the prelude, the content of the left piece of a `split`.
    pub take: Option<GlobalId>,
    /// `drop` of the prelude, the content of the right piece of a `split`.
    pub drop: Option<GlobalId>,
    /// `append` of the prelude, the content of what `join` gives.
    pub append: Option<GlobalId>,
    /// `replicate` of the prelude, what `[e; n]` is.
    pub replicate: Option<GlobalId>,
    /// `set_nth` of the prelude.
    pub set_nth: Option<GlobalId>,
    /// `length` of the prelude, the length of a content.
    pub length: Option<GlobalId>,
    /// `eq_nat` of the prelude, the decision a split on an index of a content
    /// is a `match` on (`lang.md` 3.1).
    pub eq_nat: Option<GlobalId>,
    /// `content_at_update_same` of the prelude, a step of the contents
    /// (`lang.md` 3.1).
    pub content_at_update_same: Option<GlobalId>,
    /// `content_at_update_other` of the prelude, a step of the contents.
    pub content_at_update_other: Option<GlobalId>,
    /// `content_at_append_left` of the prelude, a step of the contents.
    pub content_at_append_left: Option<GlobalId>,
    /// `content_at_append_right` of the prelude, a step of the contents.
    pub content_at_append_right: Option<GlobalId>,
    /// `content_at_replicate` of the prelude, a step of the contents.
    pub content_at_replicate: Option<GlobalId>,
    /// `content_at_contents` of the prelude, a step of the contents.
    pub content_at_contents: Option<GlobalId>,
    /// `content_at_take` of the prelude, a step of the contents.
    pub content_at_take: Option<GlobalId>,
    /// `content_at_drop` of the prelude, a step of the contents.
    pub content_at_drop: Option<GlobalId>,
    /// `take_one` of the prelude: a range of one cell holds that cell.
    pub take_one: Option<GlobalId>,
    /// `drop_one` of the prelude: dropping one more is dropping the next.
    pub drop_one: Option<GlobalId>,
    /// `append_take_drop` of the prelude: the two pieces of a cut by
    /// range, mended as they were cut, are the list.
    pub append_take_drop: Option<GlobalId>,
    /// `mend_cell` of the prelude: the pieces of a cut around one cell,
    /// mended as they were cut, are the list.
    pub mend_cell: Option<GlobalId>,
    /// `mend_update` of the prelude: mended with the cell changed, they
    /// are the list with that cell written.
    pub mend_update: Option<GlobalId>,
    /// `mend_update_after` of the prelude: mended with a cell after the one
    /// taken changed too, that change comes out of the mend.
    pub mend_update_after: Option<GlobalId>,
    /// `array_eq` of the prelude: an equation between two lists is one
    /// between the arrays they are.
    pub array_eq: Option<GlobalId>,
    /// `drop_drop` of the prelude: the back of a back is a back of the
    /// list.
    pub drop_drop: Option<GlobalId>,
    /// `mend_range` of the prelude: the three pieces of a cut around a
    /// range, mended as they were cut, are the list.
    pub pieces_of_range: Option<GlobalId>,
    /// `length_update` of the prelude, a step of the contents.
    pub length_update: Option<GlobalId>,
    /// `length_append` of the prelude, a step of the contents.
    pub length_append: Option<GlobalId>,
    /// `length_take` of the prelude, a step of the contents.
    pub length_take: Option<GlobalId>,
    /// `length_take_any` of the prelude: the length of a `take`, with no
    /// premise (`lang.md` 2.10).
    pub length_take_any: Option<GlobalId>,
    /// `length_drop` of the prelude, a step of the contents.
    pub length_drop: Option<GlobalId>,
    /// `length_contents` of the prelude, a step of the contents.
    pub length_contents: Option<GlobalId>,
    /// `length_replicate` of the prelude, a step of the contents.
    pub length_replicate: Option<GlobalId>,
    /// `length_set_nth` of the prelude, a step of the contents.
    pub length_set_nth: Option<GlobalId>,
    /// `set_nth_append` of the prelude, a step of the contents.
    pub set_nth_append: Option<GlobalId>,
    /// `Ref` of `memory.lus`, the former of the type of an address: one word,
    /// never null, of class `*` whatever it points to (`lang.md` 2.10).
    pub ref_type: Option<GlobalId>,
    /// `Part` of `memory.lus`, the positive rationals: how much of a right a
    /// token is, written as a continued fraction (`lang.md` 2.10).
    pub part: Option<TypeConId>,
    /// `Part.Whole`: the part `n + 1`.
    pub part_whole: Option<CtorId>,
    /// `Part.Frac`: the part `whole + 1/rest`, with `rest` above 1.
    pub part_frac: Option<CtorId>,
    /// `Above` of `memory.lus`, the rationals above 1, the tail of a part.
    pub above_type: Option<TypeConId>,
    /// `Above.Last`: `n + 2`.
    pub above_last: Option<CtorId>,
    /// `Above.More`: `n + 1 + 1/rest`, with `rest` above 1.
    pub above_more: Option<CtorId>,
    /// `part_sum` of `memory.lus`, the sum of two parts.
    pub part_sum: Option<GlobalId>,
    /// `part_half` of `memory.lus`, the half of a part.
    pub part_half: Option<GlobalId>,
    /// `part_of` of `memory.lus`, the product of two parts: the part of a
    /// token held inside a content whose access has a part.
    pub part_of: Option<GlobalId>,
    /// `PartLe` of `memory.lus`, the order of parts.
    pub part_le: Option<GlobalId>,
    /// `PartLt` of `memory.lus`, the strict order of parts.
    pub part_lt: Option<GlobalId>,
    /// `Access` of `memory.lus`, the token that is the right to use a cell
    /// (`lang.md` 2.10).
    pub access: Option<GlobalId>,
    /// `Alloc` of `memory.lus`, the token that is the right to free an
    /// allocation (`lang.md` 4.2).
    pub alloc: Option<GlobalId>,
    /// `Frozen` of `memory.lus`, the fact that a part of the access to a
    /// cell is gone for good (`lang.md` 4.6).
    pub frozen: Option<GlobalId>,
    /// `Shell` of `memory.lus`, what is left of the access to a record when
    /// its fields are taken. Only the cut by field makes one and only the
    /// mend takes one.
    pub shell: Option<GlobalId>,
    /// `Full` of the prelude, which says that a content is full: a goal form
    /// (`lang.md` 3.1).
    pub full: Option<TypeConId>,
    /// Its `.Full` constructor.
    pub full_of: Option<CtorId>,
    /// `Filled` of the prelude, a declared type former: every cell of every
    /// array in a value is full (`lang.md` 3.1).
    pub filled: Option<GlobalId>,
    /// `pack` of `bytes.lus`, a value at alignment 1.
    pub pack: Option<GlobalId>,
    /// `Splits` of the prelude, a declared type former: every token a content
    /// of the type holds has a part (`lang.md` 3.7).
    pub splits: Option<GlobalId>,
    /// `size` of `memory.lus`, the size of a type in bytes.
    pub size: Option<GlobalId>,
    /// `layout` of the prelude, the layout of a type as data: declared with
    /// no body, and computed by the checker (`lang.md` 2.10, section 5).
    pub layout: Option<GlobalId>,
    /// `Layout` of the prelude, the type of its result.
    pub layout_type: Option<TypeConId>,
    /// Its constructors `.Scalar`, `.Array`, `.Unaligned`, `.Record`,
    /// `.Field`, `.Erased`, `.End`, `.Tagged`, `.Untagged`, `.Choice`,
    /// `.Last` and `.OneWord`, in that order.
    pub layouts: [Option<CtorId>; 12],
    /// The constructors of `Scalar` of the prelude: `.Number`, `.Byte`,
    /// `.Address` and `.Code`, in that order.
    pub scalars: [Option<CtorId>; 4],
    /// `rep` of the prelude, a value seen through the layout of its type:
    /// declared with no body, and computed by the checker (`lang.md` 2.10).
    pub rep: Option<GlobalId>,
    /// `Rep` of the prelude, the type of a value seen through a layout.
    pub rep_type: Option<GlobalId>,
    /// `rep_cells` of the prelude, the cells of an array seen so.
    pub rep_cells: Option<GlobalId>,
    /// `held` of the prelude: a value the program has in hand is filled
    /// (`lang.md` 2.10). The kernel takes it of such a value alone.
    pub held: Option<GlobalId>,
    /// The lemmas of the prelude a proof of `Filled` is written with:
    /// `filled_no_array`, `solid_no_array`, `filled_cons`, `filled_append`,
    /// `filled_contents`, `filled_replicate`, `filled_take`, `filled_drop`,
    /// `filled_update` and `has_array`, in that order (`lang.md` 3.1).
    pub filled_steps: [Option<GlobalId>; 10],
    /// `filled_at` of the prelude: a cell of full cells, at an index inside
    /// them, is full (`lang.md` 3.1).
    pub filled_at: Option<GlobalId>,
    /// `nth` of the prelude, the element of a list at an index.
    pub nth: Option<GlobalId>,
    /// `filled_nth` of the prelude: an element of filled values, at an index
    /// inside them, is filled (`lang.md` 3.1).
    pub filled_nth: Option<GlobalId>,
    /// `full_parts` of the prelude: a full content taken apart into its
    /// value, the proof that the value is filled, and the equation with
    /// `.Init` of it (`lang.md` 4.6).
    pub full_parts: Option<GlobalId>,
    /// `.Unit` of the prelude, the value of a record with no field seen so.
    pub unit_value: Option<CtorId>,
    /// `.None` and `.Some` of `Option` of the prelude.
    pub options: [Option<CtorId>; 2],
    /// `.Ok` and `.Error` of `Result` of the prelude.
    pub results: [Option<CtorId>; 2],
    /// `.Yes` of `Bool` of the prelude.
    pub yes: Option<CtorId>,
    /// `.No` of `Bool`.
    pub no: Option<CtorId>,
    /// `address` of `memory.lus`, the number of an address (`lang.md`
    /// 2.10).
    pub address: Option<GlobalId>,
    /// `align` of `memory.lus`, the alignment of a type in bytes
    /// (`lang.md` 2.10).
    pub align: Option<GlobalId>,
    /// `Byte` of the prelude, one byte (`lang.md` 2.10).
    pub byte: Option<GlobalId>,
    /// `Unaligned` of `bytes.lus`: a type at alignment 1 (`lang.md`
    /// section 5).
    pub unaligned: Option<GlobalId>,
    /// `at_cell` of `memory.lus`, the address of one cell of an array.
    pub at_cell: Option<GlobalId>,
    /// `at_offset` of `memory.lus`, the address of a range of an array.
    pub at_offset: Option<GlobalId>,
    /// `retype` of `memory.lus`, the same address at another type
    /// (`lang.md` 2.10).
    pub retype: Option<GlobalId>,
    /// `read` of `memory.lus`, a read at a type of class `*`: what `p.deref`
    /// stands for where a value is expected (`lang.md` 2.10).
    pub read: Option<GlobalId>,
    /// `move_out` of `memory.lus`, a read at any other type.
    pub move_out: Option<GlobalId>,
    /// `write` of `memory.lus`, a write over `.Uninit`: what `mut p.deref = e`
    /// stands for.
    pub write: Option<GlobalId>,
    /// `set` of `memory.lus`, a write over a content of class `*`.
    pub set: Option<GlobalId>,
    /// `read_at` of `memory.lus`, `read` at an index.
    pub read_at: Option<GlobalId>,
    /// `move_out_at` of `memory.lus`, `move_out` at an index.
    pub move_out_at: Option<GlobalId>,
    /// `write_at` of `memory.lus`, `write` at an index.
    pub write_at: Option<GlobalId>,
    /// `set_at` of `memory.lus`, `set` at an index.
    pub set_at: Option<GlobalId>,
    /// `index` of `memory.lus`, what `x[i].ref` stands for.
    pub index: Option<GlobalId>,
    /// `slice` of `memory.lus`, the address of a range of an array.
    pub slice: Option<GlobalId>,
    /// `alloca` of `memory.lus`, an array in the frame whose length runs.
    pub alloca: Option<GlobalId>,
    /// `alloc` of `memory.lus`, which gives a new cell of the heap: it has
    /// an equation in the checker's memory (`lang.md` 2.15).
    pub allocate: Option<GlobalId>,
    /// `alloc_array` of `memory.lus`, which gives a new array of the heap.
    pub allocate_array: Option<GlobalId>,
    /// `resize_array` of `memory.lus`, `realloc`.
    pub resize_array: Option<GlobalId>,
    /// `free` of `memory.lus`, which ends a cell of the heap.
    pub free: Option<GlobalId>,
    /// `free_array` of `memory.lus`, which ends an array of the heap.
    pub free_array: Option<GlobalId>,
    /// `move_array` of `memory.lus`, `memmove` into an empty array.
    pub move_array: Option<GlobalId>,
    /// `offset_of_offset` of `memory.lus`, a law of addresses: a range of a
    /// range is a range of the array.
    pub offset_of_offset: Option<GlobalId>,
    /// `cell_of_offset` of `memory.lus`, a law of addresses: a cell of a
    /// range is a cell of the array.
    pub cell_of_offset: Option<GlobalId>,
    /// `forget` of `memory.lus`, the move that empties a content of class
    /// `*` (`lang.md` 2.10).
    pub forget: Option<GlobalId>,
    /// `forget_at` of `memory.lus`, `forget` at one cell of an array.
    pub forget_at: Option<GlobalId>,
    /// `spread` of `memory.lus`, the move from an empty array to its empty
    /// cells.
    pub spread: Option<GlobalId>,
    /// `gather` of `memory.lus`, the move from empty cells to an empty array.
    pub gather: Option<GlobalId>,
    /// `split_part` of `memory.lus`, the split of an access by part
    /// (`lang.md` 4.6).
    pub split_part: Option<GlobalId>,
    /// `join_part` of `memory.lus`, the join of two parts of an access.
    pub join_part: Option<GlobalId>,
    /// `cut` of `memory.lus`, the cut of an access to an array at an index.
    pub cut_range: Option<GlobalId>,
    /// `mend` of `memory.lus`, the mend of the accesses to two ranges.
    pub mend_range: Option<GlobalId>,
    /// `as_cell` of `memory.lus`, the access to an array of one cell as the
    /// access to that cell.
    pub as_cell: Option<GlobalId>,
    /// `as_array` of `memory.lus`, the other way.
    pub as_array: Option<GlobalId>,
    /// `freeze` of `memory.lus`, which gives a part of an access up for the
    /// fact `Frozen`.
    pub freeze: Option<GlobalId>,
    /// `thaw` of `memory.lus`, which reads through a `Frozen`.
    pub thaw: Option<GlobalId>,
    /// `split_alloc` of `memory.lus`, the split of an `Alloc` by part.
    pub split_alloc: Option<GlobalId>,
    /// `join_alloc` of `memory.lus`, the join of two parts of an `Alloc`.
    pub join_alloc: Option<GlobalId>,
    /// `Device` of `device.lus`, the right to use a register of the
    /// hardware (`lang.md` 4.2).
    pub device: Option<GlobalId>,
    /// `split_device` of `device.lus`, the split of a `Device` by part.
    pub split_device: Option<GlobalId>,
    /// `join_device` of `device.lus`, the join of two parts of a `Device`.
    pub join_device: Option<GlobalId>,
    /// `cut_device` of `device.lus`, the cut of the `Device` of an array at
    /// an index (`lang.md` 4.6).
    pub cut_device: Option<GlobalId>,
    /// `mend_device` of `device.lus`, the mend of the `Device`s of two
    /// ranges.
    pub mend_device: Option<GlobalId>,
    /// `as_cell_device` of `device.lus`, the `Device` of an array of one
    /// register as the `Device` of that register.
    pub as_cell_device: Option<GlobalId>,
    /// `as_array_device` of `device.lus`, the other way.
    pub as_array_device: Option<GlobalId>,
    /// `Stake` of `invariant.lus`, the right to cancel an invariant, a
    /// token with a part (`lang.md` 4.8).
    pub stake: Option<GlobalId>,
    /// `split_stake` of `invariant.lus`, the split of a `Stake` by part.
    pub split_stake: Option<GlobalId>,
    /// `join_stake` of `invariant.lus`, the join of two parts of a `Stake`.
    pub join_stake: Option<GlobalId>,
    /// `Seen` of `atomic.lus`, what a thread has seen of an atomic cell, a
    /// token with a part (`lang.md` 4.10).
    pub seen: Option<GlobalId>,
    /// `split_seen` of `atomic.lus`, the split of a `Seen` by part.
    pub split_seen: Option<GlobalId>,
    /// `join_seen` of `atomic.lus`, the join of two parts of a `Seen`.
    pub join_seen: Option<GlobalId>,
    /// `bounded` of `memory.lus`, the fact that the part of an access held
    /// is at most 1 (`lang.md` 4.6).
    pub bounded: Option<GlobalId>,
    /// `apart` of `memory.lus`, the fact that two accesses whose parts sum
    /// above 1 are at two addresses.
    pub apart: Option<GlobalId>,
    /// `apart_ranges` of `memory.lus`, the same of two ranges of one array.
    pub apart_ranges: Option<GlobalId>,
    /// `agree` of `memory.lus`, the fact that two parts of one address hold
    /// the same content.
    pub agree: Option<GlobalId>,
    /// `below_frozen` of `memory.lus`, the fact that every part held of a
    /// frozen cell is below 1.
    pub below_frozen: Option<GlobalId>,
    /// `Aligned` of `memory.lus`, which a fact of `placed` speaks of.
    pub aligned: Option<GlobalId>,
    /// `placed` of `memory.lus`, the fact that the address of an access is
    /// aligned for its type, is not null and is inside its allocation.
    pub placed: Option<GlobalId>,
    /// `bytes_of` of `bytes.lus`, the address of the bytes of a cell
    /// (`lang.md` 2.10).
    pub bytes_of: Option<GlobalId>,
    /// `value_at` of `bytes.lus`, the address of a cell over bytes.
    pub value_at: Option<GlobalId>,
    /// `value_at_bytes_of` of `bytes.lus`, the law that the cell over the
    /// bytes of a cell is that cell.
    pub value_at_bytes_of: Option<GlobalId>,
    /// `bytes_of_value_at` of `bytes.lus`, the law that the bytes of the
    /// cell over some bytes are those bytes (`lang.md` 2.10).
    pub bytes_of_value_at: Option<GlobalId>,
    /// `from_to_bytes` of `bytes.lus`, the law that the value the bytes of
    /// a value are is that value.
    pub from_to_bytes: Option<GlobalId>,
    /// `aligned_bytes` of `bytes.lus`, the lemma that the bytes of a cell
    /// are aligned for its type where the cell is.
    pub aligned_bytes: Option<GlobalId>,
    /// `Valid` of `bytes.lus`: bytes that are a value of a type, a type of
    /// one constructor (`lang.md` 3.5).
    pub valid: Option<TypeConId>,
    /// Its constructor, of the value and the proofs.
    pub valid_ctor: Option<CtorId>,
    /// `address_rep` of `bytes.lus`, what `rep` gives of an address.
    pub address_rep: Option<GlobalId>,
    /// `low_byte` of `bytes.lus`, the lowest byte of a number, which
    /// computes on a literal.
    pub low_byte: Option<GlobalId>,
    /// `held_bounded` of `bytes.lus`: a value in hand has every address
    /// bounded.
    pub held_bounded: Option<GlobalId>,
    /// What a proof of `Valid` is written with (`lang.md` 3.5):
    /// `from_numbers`, `address_as`, `read_numbers`, `read_numbers_at`,
    /// `read_address`, `bounded_as`, `bounded_smaller`, `Bounded`,
    /// `BoundedScalar`, `bytes_len`, `reads_to_bytes`, `number_at`,
    /// `read_number_at` and `exact_to_bytes` of `bytes.lus`.
    pub valid_steps: [Option<GlobalId>; 14],
    /// `plain_array` of `bytes.lus`, the lemma that an array of a type of
    /// which every list of numbers is a value is such a type too: the proof
    /// of `Valid` at an array over numbers (`lang.md` 3.5).
    pub plain_array: Option<GlobalId>,
    /// `Kept` of `bytes.lus`: bytes that an access at a part may become a
    /// cell of a type over, a type of two constructors (`lang.md` 3.5).
    pub kept: Option<TypeConId>,
    /// Its constructor at part 1.
    pub kept_alone: Option<CtorId>,
    /// Its constructor of a filled value whose bytes they are.
    pub kept_exact: Option<CtorId>,
    /// `numbers` of `bytes.lus`, the bytes that a list of `u8` is.
    pub numbers: Option<GlobalId>,
    /// `to_bytes` of `bytes.lus`, the bytes that a value is.
    pub to_bytes: Option<GlobalId>,
    /// `content_bytes` of `bytes.lus`, the bytes of the content of a cell.
    pub content_bytes: Option<GlobalId>,
    /// `number` of `bytes.lus`, the byte that is a number.
    pub byte_number: Option<GlobalId>,
    /// `piece` of `bytes.lus`, one byte of an address.
    pub byte_piece: Option<GlobalId>,
    /// `integer_bytes` of `bytes.lus`, the bytes of an integer: what `rep`
    /// gives of one.
    pub integer_bytes: Option<GlobalId>,
    /// `as_bytes` of `bytes.lus`, the move from the access to a cell to the
    /// access to its bytes (`lang.md` 4.6).
    pub as_bytes: Option<GlobalId>,
    /// `as_full_bytes` of `bytes.lus`, the same move below part 1, from a
    /// cell that holds a value.
    pub as_full_bytes: Option<GlobalId>,
    /// `as_value` of `bytes.lus`, the move from the access to bytes that
    /// are a value to the access to the cell.
    pub as_value: Option<GlobalId>,
    /// `as_uninit` of `bytes.lus`, the same move over bytes that nothing
    /// defined.
    pub as_uninit: Option<GlobalId>,
}

impl Builtins {
    /// The extern of `machine.lus` that the checker computes on literals,
    /// when `id` is one (`lang.md` 2.11 and 2.15). It is the one list of
    /// them that evaluation, strict evaluation and the table of what never
    /// reduces read.
    pub fn computed(&self, id: GlobalId) -> Option<Computed> {
        let is = |slot: &Option<GlobalId>| *slot == Some(id);
        let at = |slots: &[Option<GlobalId>]| slots.iter().position(is);
        if is(&self.nat_of_u64) {
            return Some(Computed::Nat);
        }
        if is(&self.int_of) {
            return Some(Computed::Int);
        }
        if let Some(found) = at(&self.operations) {
            return Operation::ALL.get(found).copied().map(Computed::Operation);
        }
        at(&self.wrapping)
            .map(Computed::Wrapping)
            .or_else(|| at(&self.checked).map(Computed::Checked))
            .or_else(|| at(&self.conversions).map(Computed::Conversion))
    }
}

/// An extern of `machine.lus` that the checker computes on literals
/// (`lang.md` 2.11 and 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Computed {
    /// `nat`, an integer of an unsigned type as a `Nat`.
    Nat,
    /// `int`, an integer of either sign as an `Int`.
    Int,
    /// An operation an operator stands for.
    Operation(Operation),
    /// A wrapping form, by its place in `Builtins::wrapping`.
    Wrapping(usize),
    /// A checked form, by its place in `Builtins::checked`.
    Checked(usize),
    /// A conversion, by its place in `Builtins::conversions`.
    Conversion(usize),
}

impl Computed {
    /// How many keys it takes before its operands: the sign and the width
    /// of an operation, of a wrapping form and of a checked form, and those
    /// of the source and of the target of a conversion. `nat` and `int`
    /// read the keys off their literal, which comes last.
    pub fn keys(self) -> usize {
        match self {
            Computed::Nat | Computed::Int => 0,
            Computed::Operation(_) | Computed::Wrapping(_) | Computed::Checked(_) => 2,
            Computed::Conversion(_) => 4,
        }
    }
}

/// The proofs the equations of `lang.md` 2.15 put in a `Dec` or a `Result`
/// of a machine extern applied to literals. Each is a decided hole whose goal
/// is a function of the extern's parameters, so the proof at one call is it
/// applied to the literals: the equation is part of what the `extern`
/// asserts, as its type is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Equations {
    /// `lt` of `a` and `b` is `.Yes` of this when `a < b`.
    pub lt_yes: Option<DecidedId>,
    /// `lt` of `a` and `b` is `.No` of this when `a >= b`.
    pub lt_no: Option<DecidedId>,
    /// `eq` of `a` and `b` is `.No` of this when `a != b`.
    pub eq_no: Option<DecidedId>,
    /// A checked form is `.Error` of its own when what its operator owes does
    /// not hold of the two literals, in the order of `Builtins::checked`
    /// (`lang.md` 2.11).
    pub misses: [Option<DecidedId>; 7],
}

/// What an entry older than the newest mark was before a change, which a
/// rewind puts back.
#[derive(Clone)]
enum Undo {
    Global(GlobalId, GlobalDecl),
    TypeCon(TypeConId, TypeConDecl),
    Ctor(CtorId, CtorDecl),
}

/// A point in the history of a [`Signature`], which it can be taken back to:
/// how many globals, formers and constructors it held, the builtins, and how
/// many changes to older entries it had written down.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SignatureMark {
    globals: usize,
    type_cons: usize,
    ctors: usize,
    builtins: Builtins,
    undo: usize,
}

/// How many entries of each kind there were at the newest mark. A change to
/// an entry below it is written down; with no mark taken nothing is.
#[derive(Clone, Copy, Default)]
struct Watch {
    globals: u32,
    type_cons: u32,
    ctors: u32,
}

/// Everything the core knows about the top level of a program.
#[derive(Clone, Default)]
pub struct Signature {
    globals: Vec<GlobalDecl>,
    type_cons: Vec<TypeConDecl>,
    ctors: Vec<CtorDecl>,
    builtins: Builtins,
    /// The entries older than the newest mark as they were before each change
    /// since, oldest change first.
    undo: Vec<Undo>,
    watch: Watch,
    /// The class formula of each type former, one for each, computed the
    /// first time a class asks for it. Any change to a former, a constructor,
    /// the type or the body of a global, or the builtins empties every one: a
    /// formula reads all of those through the types of its fields.
    formulas: Vec<OnceLock<ClassFormula>>,
    /// The same, as a value held `tracked` reads its fields: there a
    /// `0 type` has the class its fields give (`lang.md` 2.4).
    held_formulas: Vec<OnceLock<ClassFormula>>,
    /// The top-level definitions written `0 T`: ghost constants, erased
    /// whatever the class of `T`, with no place in code (`lang.md` 1.2).
    ghosts: BTreeSet<GlobalId>,
    /// The module each global is defined in, by its number in the run, for
    /// the constructors it sees (`lang.md` 2.9).
    modules: BTreeMap<GlobalId, u32>,
    /// The functions whose result is `const U`: they run in the checker at
    /// every call (`lang.md` 2.15).
    checker_runs: BTreeSet<GlobalId>,
    /// The actions: a call of one is no term, so evaluation never unfolds
    /// it (rule 6 of `lang.md` 1.3).
    actions: BTreeSet<GlobalId>,
    /// The cells of static memory, each with what its definition gave
    /// (`lang.md` 2.2).
    statics: BTreeMap<GlobalId, StaticCell>,
    /// The cell each access to a cell of static memory is the access to.
    static_accesses: BTreeMap<GlobalId, GlobalId>,
    /// The declared values whose type is a `Ref(T)`, each with its `Device`
    /// (`lang.md` 4.2).
    devices: BTreeMap<GlobalId, GlobalId>,
    /// The declared value each such `Device` is the `Device` of.
    device_values: BTreeMap<GlobalId, GlobalId>,
    /// The declared types of the library that `Objective` answers by name,
    /// each with its answer (`lang.md` 3.8). Any other declared type is
    /// answered by its class.
    objective: BTreeMap<GlobalId, bool>,
    /// The names of the table of the library that the library declared,
    /// each with what it declared.
    known: BTreeMap<Known, Found>,
    /// The same of a global, by the global.
    known_globals: BTreeMap<GlobalId, Known>,
    /// For each global whose type is a function type, which of its binders
    /// may hold a code address: the arguments a call is read at to know
    /// whether it is a term. Computed the first time a call asks, and
    /// emptied with the class formulas, which it reads.
    code_binders: Vec<OnceLock<Vec<bool>>>,
    /// The definitional height of each global, computed the first time a
    /// conversion asks for it, and forgotten with the class formulas.
    heights: Vec<OnceLock<u32>>,
}

impl Signature {
    /// A signature that holds nothing.
    pub fn new() -> Self {
        Signature::default()
    }

    // ---- globals -----------------------------------------------------------

    /// Adds a definition or a declaration.
    pub fn add_global(&mut self, decl: GlobalDecl) -> GlobalId {
        let id = GlobalId::new(count(self.globals.len()));
        self.globals.push(decl);
        self.code_binders.push(OnceLock::new());
        self.heights.push(OnceLock::new());
        id
    }

    /// The definitional height of a global: `0` for one that does not unfold,
    /// an `extern` or an opaque definition, and one more than the highest
    /// global its body names for any other. A global met again while its
    /// own height is asked counts as `0`. Conversion unfolds the higher of two
    /// calls first, so that the two meet at one head before either unfolds
    /// past it.
    pub fn height(&self, store: &TermStore, id: GlobalId) -> u32 {
        let mut asking = Vec::new();
        self.height_asking(store, id, &mut asking)
    }

    /// The same, with the globals whose height is being asked.
    fn height_asking(&self, store: &TermStore, id: GlobalId, asking: &mut Vec<GlobalId>) -> u32 {
        if let Some(known) = self
            .heights
            .get(id.index() as usize)
            .and_then(OnceLock::get)
        {
            return *known;
        }
        let Some(decl) = self.global(id) else {
            return 0;
        };
        let body = match (decl.body, decl.unfold) {
            (Some(body), Unfold::Transparent) => body,
            _ => return 0,
        };
        if asking.contains(&id) || asking.len() >= HEIGHT_DEPTH {
            return 0;
        }
        asking.push(id);
        let mut highest = 0;
        let mut seen = BTreeSet::new();
        let mut stack = vec![body];
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            let Some(node) = store.term(term) else {
                continue;
            };
            if let Term::Global(named) = node
                && named != id
            {
                highest = highest.max(self.height_asking(store, named, asking));
            }
            if let Ok(parts) = crate::children::children(store, self, node) {
                stack.extend(parts.into_iter().map(|part| part.term));
            }
        }
        asking.pop();
        let height = highest.saturating_add(1);
        if let Some(cell) = self.heights.get(id.index() as usize) {
            let _ = cell.set(height);
        }
        height
    }

    /// What is known about a global, or `None` when there is no such global.
    pub fn global(&self, id: GlobalId) -> Option<&GlobalDecl> {
        self.globals.get(id.index() as usize)
    }

    /// Gives a body to a global that was declared without one. A forward
    /// declaration gets its body this way. Setting it twice is an error and
    /// never a panic.
    pub fn set_global_body(&mut self, id: GlobalId, body: TermId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Err(CoreError::BodyAlreadySet);
        }
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.body = Some(body);
        // A field whose type names this global now has the class of the body.
        self.forget_class_formulas();
        Ok(())
    }

    /// Makes a global with no body a declared value: the name of a cell of
    /// static memory, which a declared type or a forward declaration made a
    /// definition before its value came (`lang.md` 2.2).
    pub fn set_global_declared(&mut self, id: GlobalId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Err(CoreError::BodyAlreadySet);
        }
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.kind = GlobalKind::Extern;
        self.forget_class_formulas();
        Ok(())
    }

    /// Replaces the type of a global. The elaborator does this once, at the
    /// end of a definition, with the type it declared and every metavariable
    /// that the body solved written out: a stored type never holds a solved
    /// meta.
    pub fn set_global_ty(&mut self, id: GlobalId, ty: TermId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.ty = ty;
        // A declared former has the class of the sort that ends its type.
        self.forget_class_formulas();
        Ok(())
    }

    /// Makes a definition a ghost constant: it was written `0 T`, so it is
    /// erased and has no place in code (`lang.md` 1.2). The elaborator says
    /// so as it declares the global, so a rewind to before the declaration
    /// takes it back with the global.
    pub fn set_ghost(&mut self, id: GlobalId) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.ghosts.insert(id);
        Ok(())
    }

    /// True when the global is a definition written `0 T`, a ghost constant.
    pub fn is_ghost(&self, id: GlobalId) -> bool {
        self.ghosts.contains(&id)
    }

    /// Says which module the global is defined in. The elaborator says so as
    /// it declares the global, so a rewind takes it back with the global.
    pub fn set_module(&mut self, id: GlobalId, module: u32) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.modules.insert(id, module);
        Ok(())
    }

    /// The module the global is defined in, when the run said one.
    pub fn module(&self, id: GlobalId) -> Option<u32> {
        self.modules.get(&id).copied()
    }

    /// Marks a function as one the checker runs, because its result is
    /// written `const U` (`lang.md` 2.15). The elaborator says so as it
    /// declares the global, so a rewind to before the declaration takes it
    /// back with the global.
    pub fn set_runs_in_checker(&mut self, id: GlobalId) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.checker_runs.insert(id);
        Ok(())
    }

    /// True when the global is a function whose result is `const U`.
    pub fn runs_in_checker(&self, id: GlobalId) -> bool {
        self.checker_runs.contains(&id)
    }

    /// Makes a declared value a cell of static memory (`lang.md` 2.2). The
    /// elaborator says so as it declares the cell and its access, so a
    /// rewind to before the declaration takes it back with them.
    pub fn set_static(&mut self, id: GlobalId, cell: StaticCell) -> Result<(), CoreError> {
        let count = self.globals.len();
        if id.index() as usize >= count || cell.access.index() as usize >= count {
            return Err(CoreError::BadId);
        }
        self.statics.insert(id, cell);
        self.static_accesses.insert(cell.access, id);
        Ok(())
    }

    /// What the cell of static memory `id` was made with. `None` when the
    /// global is no such cell.
    pub fn static_cell(&self, id: GlobalId) -> Option<&StaticCell> {
        self.statics.get(&id)
    }

    /// The cell of static memory that the global `id` is the access to.
    pub fn static_of_access(&self, id: GlobalId) -> Option<GlobalId> {
        self.static_accesses.get(&id).copied()
    }

    /// Every cell of static memory, in the order they were declared.
    pub fn statics(&self) -> impl Iterator<Item = (GlobalId, &StaticCell)> {
        self.statics.iter().map(|(id, cell)| (*id, cell))
    }

    /// Gives a declared value whose type is a `Ref(T)` its `Device`, a
    /// declared value no name of a program reaches (`lang.md` 4.2). The
    /// elaborator says so as it declares the `Device`, so a rewind to before
    /// the declaration takes it back with it.
    pub fn set_device(&mut self, value: GlobalId, device: GlobalId) -> Result<(), CoreError> {
        let count = self.globals.len();
        if value.index() as usize >= count || device.index() as usize >= count {
            return Err(CoreError::BadId);
        }
        self.devices.insert(value, device);
        self.device_values.insert(device, value);
        Ok(())
    }

    /// The `Device` of the declared value `value`. `None` when it has none.
    pub fn device_of(&self, value: GlobalId) -> Option<GlobalId> {
        self.devices.get(&value).copied()
    }

    /// The declared value that the global `device` is the `Device` of.
    pub fn value_of_device(&self, device: GlobalId) -> Option<GlobalId> {
        self.device_values.get(&device).copied()
    }

    /// Every declared value that has a `Device`, with it, in the order the
    /// values were declared.
    pub fn devices(&self) -> impl Iterator<Item = (GlobalId, GlobalId)> {
        self.devices.iter().map(|(value, device)| (*value, *device))
    }

    /// Makes a global an action: a call of it is no term, and evaluation
    /// never unfolds it (rule 6 of `lang.md` 1.3). Whoever works out the
    /// table of actions says so here, since evaluation reads the signature
    /// and no table of a pass. A rewind to before the declaration takes it
    /// back with the global.
    pub fn set_action(&mut self, id: GlobalId) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.actions.insert(id);
        Ok(())
    }

    /// Takes the global `id` out of the table of actions.
    pub fn unset_action(&mut self, id: GlobalId) {
        self.actions.remove(&id);
    }

    /// Says that the library declared a name of its table as `found`, and
    /// fills the field of the builtins the table gives it. A rewind to
    /// before the declaration takes it back with it.
    pub fn set_known(&mut self, known: Known, found: Found) {
        if let Some(Found::Global(id)) = self.known.insert(known, found) {
            self.known_globals.remove(&id);
        }
        if let Found::Global(id) = found {
            self.known_globals.insert(id, known);
        }
        fill(self.builtins_mut(), known, found);
    }

    /// What the library declared for a name of its table, when it did.
    pub fn known(&self, known: Known) -> Option<Found> {
        self.known.get(&known).copied()
    }

    /// The global the library declared for a name of its table, when it
    /// declared one.
    pub fn known_global(&self, known: Known) -> Option<GlobalId> {
        match self.known(known)? {
            Found::Global(id) => Some(id),
            Found::Type(_) | Found::Ctor(_) => None,
        }
    }

    /// The name of the table a global is, when it is one.
    pub fn known_of(&self, id: GlobalId) -> Option<Known> {
        self.known_globals.get(&id).copied()
    }

    /// Says whether a declared type of the library is objective, where its
    /// class alone does not say it (`lang.md` 3.8).
    pub fn set_objective(&mut self, id: GlobalId, objective: bool) {
        self.objective.insert(id, objective);
    }

    /// Whether a declared type is objective, when the library says it by
    /// name.
    pub fn objective_by_name(&self, id: GlobalId) -> Option<bool> {
        self.objective.get(&id).copied()
    }

    /// True when the global is an action.
    pub fn is_action(&self, id: GlobalId) -> bool {
        self.actions.contains(&id)
    }

    /// True when the signature holds an action. With none, every call of a
    /// definition whose arguments are closed is a term.
    pub fn has_actions(&self) -> bool {
        !self.actions.is_empty()
    }

    /// Which binders of a global may hold a code address, when a call asked
    /// since the last change to the declarations.
    pub fn code_binders(&self, id: GlobalId) -> Option<&[bool]> {
        Some(
            self.code_binders
                .get(id.index() as usize)?
                .get()?
                .as_slice(),
        )
    }

    /// Keeps which binders of a global may hold a code address. It takes a
    /// shared borrow, as [`Signature::keep_class_formula`] does.
    pub fn keep_code_binders(&self, id: GlobalId, binders: Vec<bool>) {
        if let Some(cell) = self.code_binders.get(id.index() as usize) {
            let _ = cell.set(binders);
        }
    }

    /// How many globals the signature holds.
    pub fn global_count(&self) -> u32 {
        count(self.globals.len())
    }

    // ---- type formers ------------------------------------------------------

    /// Adds a type former. Its list of constructors starts empty, and
    /// `add_ctor` fills it in declaration order.
    pub fn add_type_con(&mut self, mut decl: TypeConDecl) -> TypeConId {
        decl.ctors.clear();
        let id = TypeConId::new(count(self.type_cons.len()));
        self.type_cons.push(decl);
        self.forget_class_formulas();
        id
    }

    /// What is known about a type former.
    pub fn type_con(&self, id: TypeConId) -> Option<&TypeConDecl> {
        self.type_cons.get(id.index() as usize)
    }

    /// Replaces the parameters and the indices of a type former. The
    /// elaborator does this once, at the end of a `type` definition, with every
    /// metavariable that the definition solved written out: a stored telescope
    /// never holds a solved meta. Nothing else of the declaration changes.
    ///
    /// The signature holds no store, so it cannot count the binders of a
    /// telescope: giving telescopes of the same lengths as the ones that are
    /// there is the caller's duty. `zonk_telescope` gives one binder for one
    /// binder, and `zonk_type_con` checks the lengths before it calls this.
    pub fn set_type_con_telescopes(
        &mut self,
        id: TypeConId,
        params: TelescopeId,
        indices: TelescopeId,
    ) -> Result<(), CoreError> {
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.params = params;
        decl.indices = indices;
        self.forget_class_formulas();
        Ok(())
    }

    /// How many type formers the signature holds.
    pub fn type_con_count(&self) -> u32 {
        count(self.type_cons.len())
    }

    // ---- constructors ------------------------------------------------------

    /// Adds a constructor to the type it names and gives it the next number in
    /// that type. A type the signature does not hold is an error.
    pub fn add_ctor(&mut self, mut decl: CtorDecl) -> Result<CtorId, CoreError> {
        let owner = self
            .type_cons
            .get_mut(decl.type_con.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.type_con.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(decl.type_con, owner.clone()));
        }
        decl.number = count(owner.ctors.len());
        let id = CtorId::new(count(self.ctors.len()));
        owner.ctors.push(id);
        self.ctors.push(decl);
        self.forget_class_formulas();
        Ok(id)
    }

    /// What is known about a constructor.
    pub fn ctor(&self, id: CtorId) -> Option<&CtorDecl> {
        self.ctors.get(id.index() as usize)
    }

    /// Replaces the fields and the result indices of a constructor, for the
    /// same reason and under the same duty as `set_type_con_telescopes`: the
    /// caller gives a telescope of the same length, and the type this
    /// constructor belongs to, its name and its number stay as they were.
    pub fn set_ctor_telescopes(
        &mut self,
        id: CtorId,
        fields: TelescopeId,
        result_indices: Range<TermId>,
    ) -> Result<(), CoreError> {
        let decl = self
            .ctors
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.ctors {
            self.undo.push(Undo::Ctor(id, *decl));
        }
        decl.fields = fields;
        decl.result_indices = result_indices;
        self.forget_class_formulas();
        Ok(())
    }

    /// Says where a constructor is visible (`lang.md` 2.9).
    pub fn set_ctor_visible(&mut self, id: CtorId, visible: Visible) -> Result<(), CoreError> {
        let decl = self
            .ctors
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.ctors {
            self.undo.push(Undo::Ctor(id, *decl));
        }
        decl.visible = visible;
        Ok(())
    }

    /// How many constructors the signature holds, over every type.
    pub fn ctor_count(&self) -> u32 {
        count(self.ctors.len())
    }

    // ---- class formulas ----------------------------------------------------

    /// The class formula of a type former, when one was computed since the
    /// last change to the formers.
    pub fn class_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        self.formulas.get(id.index() as usize)?.get()
    }

    /// Keeps the class formula of a type former. It takes a shared borrow, so
    /// that a class can be asked for where evaluation only reads; a formula
    /// that is already there stays.
    pub fn keep_class_formula(&self, id: TypeConId, formula: ClassFormula) {
        if let Some(cell) = self.formulas.get(id.index() as usize) {
            let _ = cell.set(formula);
        }
    }

    /// The class formula of a type former as a value held `tracked` reads
    /// it, when one was computed since the last change to the formers.
    pub fn held_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        self.held_formulas.get(id.index() as usize)?.get()
    }

    /// Keeps the class formula of a type former as a value held `tracked`
    /// reads it, as [`Signature::keep_class_formula`] keeps the other.
    pub fn keep_held_formula(&self, id: TypeConId, formula: ClassFormula) {
        if let Some(cell) = self.held_formulas.get(id.index() as usize) {
            let _ = cell.set(formula);
        }
    }

    /// Empties every cached class formula, one cell for each type former.
    fn forget_class_formulas(&mut self) {
        self.formulas.clear();
        self.formulas
            .resize_with(self.type_cons.len(), OnceLock::new);
        self.held_formulas.clear();
        self.held_formulas
            .resize_with(self.type_cons.len(), OnceLock::new);
        // Whether a binder holds a code address is read off the class of
        // its type.
        self.code_binders.clear();
        self.code_binders
            .resize_with(self.globals.len(), OnceLock::new);
        // A height reads the bodies of the globals.
        self.heights.clear();
        self.heights.resize_with(self.globals.len(), OnceLock::new);
    }

    // ---- builtins ----------------------------------------------------------

    /// The names the checker treats specially.
    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// The names the checker treats specially, to set them as the prelude and
    /// `machine.lus` are read. It empties every class formula: `Str`
    /// decides a class.
    pub fn builtins_mut(&mut self) -> &mut Builtins {
        self.forget_class_formulas();
        &mut self.builtins
    }

    // ---- going back --------------------------------------------------------

    /// The point the signature stands at now, for [`Signature::rewind`]. From
    /// here on a change to an entry that is already there is written down, so
    /// that the rewind can put back what it was.
    pub fn mark(&mut self) -> SignatureMark {
        let mark = SignatureMark {
            globals: self.globals.len(),
            type_cons: self.type_cons.len(),
            ctors: self.ctors.len(),
            builtins: self.builtins,
            undo: self.undo.len(),
        };
        self.watch = Watch {
            globals: self.watch.globals.max(count(mark.globals)),
            type_cons: self.watch.type_cons.max(count(mark.type_cons)),
            ctors: self.watch.ctors.max(count(mark.ctors)),
        };
        mark
    }

    /// Takes back every entry added since `mark` and every change to an older
    /// one, the newest first, and the builtins as they were. Every class
    /// formula is computed again, as after any change.
    pub fn rewind(&mut self, mark: SignatureMark) {
        while self.undo.len() > mark.undo {
            let Some(undo) = self.undo.pop() else {
                break;
            };
            match undo {
                Undo::Global(id, decl) => {
                    if let Some(slot) = self.globals.get_mut(id.index() as usize) {
                        *slot = decl;
                    }
                }
                Undo::TypeCon(id, decl) => {
                    if let Some(slot) = self.type_cons.get_mut(id.index() as usize) {
                        *slot = decl;
                    }
                }
                Undo::Ctor(id, decl) => {
                    if let Some(slot) = self.ctors.get_mut(id.index() as usize) {
                        *slot = decl;
                    }
                }
            }
        }
        self.globals.truncate(mark.globals);
        self.ghosts
            .retain(|id| (id.index() as usize) < mark.globals);
        self.modules
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.checker_runs
            .retain(|id| (id.index() as usize) < mark.globals);
        self.actions
            .retain(|id| (id.index() as usize) < mark.globals);
        self.objective
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.known.retain(|_, found| match found {
            Found::Global(id) => (id.index() as usize) < mark.globals,
            Found::Type(id) => (id.index() as usize) < mark.type_cons,
            Found::Ctor(id) => (id.index() as usize) < mark.ctors,
        });
        self.known_globals
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.statics
            .retain(|id, cell| id.index().max(cell.access.index()) < count(mark.globals));
        self.static_accesses
            .retain(|access, id| id.index().max(access.index()) < count(mark.globals));
        self.devices
            .retain(|value, device| value.index().max(device.index()) < count(mark.globals));
        self.device_values
            .retain(|device, value| value.index().max(device.index()) < count(mark.globals));
        self.type_cons.truncate(mark.type_cons);
        self.ctors.truncate(mark.ctors);
        self.builtins = mark.builtins;
        self.forget_class_formulas();
    }
}

/// A length as a `u32`. A program never declares more than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Origin;
    use crate::store::TermStore;
    use crate::term::{SortClass, Term};

    fn a_term(store: &mut TermStore) -> TermId {
        store.add(Term::Sort(LevelId::new(0), SortClass::Any), Origin::CHECKER)
    }

    fn a_type(signature: &mut Signature, store: &mut TermStore, name: u32) -> TypeConId {
        let empty = store.add_telescope(&[]);
        signature.add_type_con(TypeConDecl {
            name: Name(name),
            params: empty,
            indices: empty,
            level: LevelId::new(0),
            class: None,
            ctors: Vec::new(),
        })
    }

    fn a_ctor(type_con: TypeConId, store: &mut TermStore, name: u32) -> CtorDecl {
        CtorDecl {
            name: Name(name),
            type_con,
            fields: store.add_telescope(&[]),
            result_indices: Range::empty(),
            // A wrong number on purpose: `add_ctor` sets the right one.
            number: 99,
            visible: Visible::Everywhere,
        }
    }

    #[test]
    fn a_global_comes_back_as_it_was_declared() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        });
        let decl = signature.global(id);
        assert_eq!(decl.map(|d| d.name), Some(Name(1)));
        assert_eq!(decl.map(|d| d.kind), Some(GlobalKind::Extern));
        assert_eq!(decl.and_then(|d| d.body), None);
        assert_eq!(signature.global_count(), 1);
    }

    #[test]
    fn a_forward_declaration_gets_its_body_later() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        assert_eq!(signature.global(id).and_then(|d| d.body), Some(body));
    }

    #[test]
    fn setting_a_body_twice_is_an_error_and_not_a_panic() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let other = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        assert_eq!(
            signature.set_global_body(id, other),
            Err(CoreError::BodyAlreadySet)
        );
        // The first body stays.
        assert_eq!(signature.global(id).and_then(|d| d.body), Some(body));
    }

    #[test]
    fn a_rewind_takes_back_what_was_declared_and_changed_since_the_mark() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let older = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let nat = a_type(&mut signature, &mut store, 2);
        let zero = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        let mark = signature.mark();
        assert_eq!(signature.set_global_body(older, body), Ok(()));
        assert_eq!(signature.set_global_ty(older, body), Ok(()));
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 4));
        let _ = a_type(&mut signature, &mut store, 5);
        signature.builtins_mut().nat = Some(nat);
        signature.rewind(mark);
        let decl = signature.global(older);
        assert_eq!(decl.map(|d| (d.ty, d.body)), Some((ty, None)));
        assert_eq!(
            signature.type_con(nat).map(|d| d.ctors.clone()),
            Some(zero.into_iter().collect())
        );
        assert_eq!(signature.type_con_count(), 1);
        assert_eq!(signature.ctor_count(), 1);
        assert_eq!(signature.global_count(), 1);
        assert_eq!(signature.builtins().nat, None);
        // The body can be given again, as if nothing had happened.
        assert_eq!(signature.set_global_body(older, body), Ok(()));
    }

    #[test]
    fn a_body_for_a_global_that_is_not_there_is_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let body = a_term(&mut store);
        assert_eq!(
            signature.set_global_body(GlobalId::new(0), body),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn a_type_former_collects_its_constructors_in_order() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let zero = signature.add_ctor(a_ctor(nat, &mut store, 2)).ok();
        let succ = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        assert!(zero.is_some() && succ.is_some());
        let both: Vec<CtorId> = zero.into_iter().chain(succ).collect();
        assert_eq!(signature.type_con(nat).map(|d| d.ctors.clone()), Some(both));
        let number = |id: Option<CtorId>| id.and_then(|id| signature.ctor(id)).map(|c| c.number);
        assert_eq!(number(zero), Some(0));
        assert_eq!(number(succ), Some(1));
        assert_eq!(signature.ctor_count(), 2);
        assert_eq!(signature.type_con_count(), 1);
    }

    #[test]
    fn two_types_keep_their_own_constructors() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        let second = a_type(&mut signature, &mut store, 2);
        let a = signature.add_ctor(a_ctor(first, &mut store, 3));
        let b = signature.add_ctor(a_ctor(second, &mut store, 4));
        assert_eq!(signature.type_con(first).map(|d| d.ctors.len()), Some(1));
        assert_eq!(signature.type_con(second).map(|d| d.ctors.len()), Some(1));
        // Each one is the first of its own type.
        assert_eq!(
            a.ok().and_then(|id| signature.ctor(id)).map(|c| c.number),
            Some(0)
        );
        assert_eq!(
            b.ok().and_then(|id| signature.ctor(id)).map(|c| c.number),
            Some(0)
        );
    }

    #[test]
    fn a_constructor_of_a_type_that_is_not_there_is_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let decl = a_ctor(TypeConId::new(0), &mut store, 1);
        assert_eq!(signature.add_ctor(decl), Err(CoreError::BadId));
    }

    #[test]
    fn an_id_the_signature_does_not_hold_gives_nothing() {
        let signature = Signature::new();
        assert!(signature.global(GlobalId::new(0)).is_none());
        assert!(signature.type_con(TypeConId::new(0)).is_none());
        assert!(signature.ctor(CtorId::new(0)).is_none());
    }

    #[test]
    fn a_type_former_takes_its_telescopes_again_and_keeps_the_rest() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let ctor = signature.add_ctor(a_ctor(nat, &mut store, 2));
        // What zonking would give back: two other ids for the same binders.
        let params = store.add_telescope(&[]);
        let indices = store.add_telescope(&[]);
        assert_eq!(
            signature.set_type_con_telescopes(nat, params, indices),
            Ok(())
        );
        let decl = signature.type_con(nat);
        assert_eq!(decl.map(|d| d.params), Some(params));
        assert_eq!(decl.map(|d| d.indices), Some(indices));
        // The name, the level and the constructors are what they were.
        assert_eq!(decl.map(|d| d.name), Some(Name(1)));
        assert_eq!(decl.map(|d| d.level), Some(LevelId::new(0)));
        assert_eq!(
            decl.map(|d| d.ctors.clone()),
            Some(ctor.into_iter().collect())
        );
    }

    #[test]
    fn a_constructor_takes_its_fields_again_and_keeps_the_rest() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let first = signature.add_ctor(a_ctor(nat, &mut store, 2)).ok();
        let id = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        let Some(id) = id else {
            panic!("the constructor was not declared");
        };
        let fields = store.add_telescope(&[]);
        let index = a_term(&mut store);
        let result_indices = store.add_terms(&[index]);
        assert_eq!(
            signature.set_ctor_telescopes(id, fields, result_indices),
            Ok(())
        );
        let decl = signature.ctor(id);
        assert_eq!(decl.map(|d| d.fields), Some(fields));
        assert_eq!(decl.map(|d| d.result_indices), Some(result_indices));
        // Its name, its type and its number stay as they were.
        assert_eq!(decl.map(|d| d.name), Some(Name(3)));
        assert_eq!(decl.map(|d| d.type_con), Some(nat));
        assert_eq!(decl.map(|d| d.number), Some(1));
        // The constructor before it is untouched.
        assert_eq!(
            first.and_then(|id| signature.ctor(id)).map(|d| d.number),
            Some(0)
        );
    }

    #[test]
    fn telescopes_for_a_declaration_that_is_not_there_are_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let empty = store.add_telescope(&[]);
        assert_eq!(
            signature.set_type_con_telescopes(TypeConId::new(0), empty, empty),
            Err(CoreError::BadId)
        );
        assert_eq!(
            signature.set_ctor_telescopes(CtorId::new(0), empty, Range::empty()),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn a_class_formula_is_kept_until_a_former_changes() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::Many));
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A formula that is there stays when another one is offered.
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::One));
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A new constructor may add a field of another class.
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 2));
        assert_eq!(signature.class_formula(nat), None);
        // A former the signature does not hold keeps nothing.
        signature.keep_class_formula(TypeConId::new(7), ClassFormula::Constant(Class::Zero));
        assert_eq!(signature.class_formula(TypeConId::new(7)), None);
    }

    #[test]
    fn a_new_former_forgets_every_formula() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        signature.keep_class_formula(first, ClassFormula::Constant(Class::Zero));
        let second = a_type(&mut signature, &mut store, 2);
        // The first may mention the second through a parameter, and nothing
        // tells the signature it does not.
        assert_eq!(signature.class_formula(first), None);
        signature.keep_class_formula(second, ClassFormula::Constant(Class::One));
        assert_eq!(
            signature.class_formula(second),
            Some(&ClassFormula::Constant(Class::One))
        );
    }

    #[test]
    fn a_body_a_type_or_the_builtins_forget_every_formula() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let ty = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(2),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let kept = ClassFormula::Constant(Class::One);
        signature.keep_class_formula(nat, kept.clone());
        let body = a_term(&mut store);
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, kept.clone());
        let other = a_term(&mut store);
        assert_eq!(signature.set_global_ty(id, other), Ok(()));
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, kept.clone());
        signature.builtins_mut().str_type = Some(id);
        assert_eq!(signature.class_formula(nat), None);
        // A body refused keeps what is there.
        signature.keep_class_formula(nat, kept.clone());
        assert_eq!(
            signature.set_global_body(id, body),
            Err(CoreError::BodyAlreadySet)
        );
        assert_eq!(signature.class_formula(nat), Some(&kept));
    }

    #[test]
    fn the_builtins_start_unset_and_are_set_one_by_one() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        assert_eq!(signature.builtins(), &Builtins::default());
        assert!(signature.builtins().nat.is_none());
        let nat = a_type(&mut signature, &mut store, 1);
        signature.builtins_mut().nat = Some(nat);
        assert_eq!(signature.builtins().nat, Some(nat));
        assert!(signature.builtins().succ.is_none());
    }

    #[test]
    fn a_function_the_checker_runs_is_marked_and_a_rewind_takes_the_mark_back() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let declare = |signature: &mut Signature| {
            signature.add_global(GlobalDecl {
                name: Name(1),
                ty,
                body: None,
                unfold: Unfold::Transparent,
                kind: GlobalKind::Extern,
            })
        };
        let plain = declare(&mut signature);
        let mark = signature.mark();
        let runs = declare(&mut signature);
        assert_eq!(signature.set_runs_in_checker(runs), Ok(()));
        assert!(signature.runs_in_checker(runs));
        assert!(!signature.runs_in_checker(plain));
        signature.rewind(mark);
        // The next global takes the same number and starts unmarked.
        let again = declare(&mut signature);
        assert_eq!(again, runs);
        assert!(!signature.runs_in_checker(again));
    }

    #[test]
    fn marking_a_global_that_is_not_there_is_an_error_and_not_a_panic() {
        let mut signature = Signature::new();
        assert_eq!(
            signature.set_runs_in_checker(GlobalId::new(3)),
            Err(CoreError::BadId)
        );
        assert_eq!(
            signature.set_action(GlobalId::new(3)),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn an_action_is_marked_and_a_rewind_takes_the_mark_back() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let declare = |signature: &mut Signature| {
            signature.add_global(GlobalDecl {
                name: Name(1),
                ty,
                body: None,
                unfold: Unfold::Transparent,
                kind: GlobalKind::Extern,
            })
        };
        let plain = declare(&mut signature);
        assert!(!signature.has_actions());
        let mark = signature.mark();
        let acts = declare(&mut signature);
        assert_eq!(signature.set_action(acts), Ok(()));
        assert!(signature.is_action(acts));
        assert!(!signature.is_action(plain));
        assert!(signature.has_actions());
        signature.rewind(mark);
        let again = declare(&mut signature);
        assert_eq!(again, acts);
        assert!(!signature.is_action(again));
        assert!(!signature.has_actions());
    }

    #[test]
    fn what_holds_a_code_address_is_kept_until_a_declaration_changes() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        assert_eq!(signature.code_binders(id), None);
        signature.keep_code_binders(id, vec![true, false]);
        assert_eq!(signature.code_binders(id), Some(&[true, false][..]));
    }
}
