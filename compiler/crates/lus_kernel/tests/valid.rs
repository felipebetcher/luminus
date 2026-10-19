//! Whether an access to bytes may become a cell of a type, by the rules of
//! `Kept` in `lang.md` 3.5: the type says what each of its bytes has to be,
//! and the bytes are read as far as they are written.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::Kernel;
use lus_kernel::Why;
use lus_kernel::eval::eval;
use lus_kernel::typing::Context;
use lus_kernel::valid::kept;
use lus_kernel::value::Env;

/// The declarations the rules name: `Byte`, `Ref`, `piece`, `append` and
/// `to_bytes`, with a byte and an address.
struct Fx {
    m: Memory,
    byte_ty: TermId,
    ref_type: GlobalId,
    piece: GlobalId,
    number: GlobalId,
    append: GlobalId,
    to_bytes: GlobalId,
    /// `a: Byte`.
    a: TermId,
    /// `at: Ref(u64)`.
    at: TermId,
}

impl Fx {
    fn new() -> Fx {
        let mut m = Memory::new();
        // The parts as data, which the reading of bytes below part 1 names.
        let nat_ty = m.nat_ty;
        m.b.parts(nat_ty);
        let b = &mut m.b;
        let many = b.sort_of(SortClass::Many);
        let byte = b.declare_global("Byte", many, None, Unfold::Transparent, GlobalKind::Extern);
        let byte_ty = b.global(byte);

        // Ref: function (T: Type) -> * Type
        let sort = b.sort();
        let t = b.erased("T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[t], many);
        let ref_type = b.declare_global("Ref", ty, None, Unfold::Transparent, GlobalKind::Extern);

        // piece: function (T: Type, of: Ref(T), k: Nat) -> Byte
        let sort = b.sort();
        let t = b.erased("T", sort);
        let head = b.global(ref_type);
        let elem = b.var(0);
        let of_ty = b.app(head, &[elem]);
        let of = b.erased("of", of_ty);
        let k = b.erased("k", m.nat_ty);
        let ty = b.pi(&[t, of, k], byte_ty);
        let piece = b.declare("piece", ty);

        // number: function (n: u64) -> Byte
        let n = b.erased("n", m.u64_ty);
        let ty = b.pi(&[n], byte_ty);
        let number = b.declare("number", ty);

        // append: function (T: Type, left: List(T), right: List(T)) -> List(T)
        let sort = b.sort();
        let t = b.erased("T", sort);
        let list = b.type_con(m.list);
        let elem = b.var(0);
        let left_ty = b.app(list, &[elem]);
        let left = b.erased("left", left_ty);
        let elem = b.var(1);
        let right_ty = b.app(list, &[elem]);
        let right = b.erased("right", right_ty);
        let elem = b.var(2);
        let result = b.app(list, &[elem]);
        let ty = b.pi(&[t, left, right], result);
        let append = b.declare("append", ty);

        // to_bytes: function (T: Type, item: T) -> List(Content(Byte))
        let sort = b.sort();
        let t = b.erased("T", sort);
        let item_ty = b.var(0);
        let item = b.erased("item", item_ty);
        let content = b.type_con(m.cell);
        let cell = b.app(content, &[byte_ty]);
        let result = b.app(list, &[cell]);
        let ty = b.pi(&[t, item], result);
        let to_bytes = b.declare("to_bytes", ty);

        let a = b.declare("a", byte_ty);
        let a = b.global(a);
        let head = b.global(ref_type);
        let address = b.app(head, &[m.u64_ty]);
        let at = b.declare("at", address);
        let at = b.global(at);

        let builtins = b.signature.builtins_mut();
        builtins.byte = Some(byte);
        builtins.ref_type = Some(ref_type);
        builtins.byte_piece = Some(piece);
        builtins.byte_number = Some(number);
        builtins.append = Some(append);
        builtins.to_bytes = Some(to_bytes);
        Fx {
            m,
            byte_ty,
            ref_type,
            piece,
            number,
            append,
            to_bytes,
            a,
            at,
        }
    }

    /// `Content(Byte)`.
    fn cell(&mut self) -> TermId {
        self.m.cell_of(self.byte_ty)
    }

    /// `.Init(a)`.
    fn full(&mut self) -> TermId {
        self.m.init_of(self.byte_ty, self.a)
    }

    /// `.Uninit`.
    fn empty(&mut self) -> TermId {
        self.m.uninit_of(self.byte_ty)
    }

    /// `.Init(piece(of, k))`.
    fn piece(&mut self, of: TermId, k: u64) -> TermId {
        let head = self.m.b.global(self.piece);
        let k = self.m.b.nat_lit(k);
        let byte = self.m.b.app(head, &[self.m.u64_ty, of, k]);
        self.m.init_of(self.byte_ty, byte)
    }

    /// `.Init(number(n))`.
    fn number(&mut self, n: u64) -> TermId {
        let head = self.m.b.global(self.number);
        let n = self.m.b.u64_lit(n);
        let byte = self.m.b.app(head, &[n]);
        self.m.init_of(self.byte_ty, byte)
    }

    /// `(first: u64, second: u64)`.
    fn two_words(&mut self) -> TermId {
        let first = self.m.b.binder(Mark::Many, "first", self.m.u64_ty);
        let second = self.m.b.binder(Mark::Many, "second", self.m.u64_ty);
        self.m.b.tuple_ty(&[first, second])
    }

    /// The written list of `items`.
    fn list(&mut self, items: &[TermId]) -> TermId {
        let cell = self.cell();
        self.m.list_ctors(cell, items)
    }

    /// `[item; count]`.
    fn run(&mut self, item: TermId, count: u64) -> TermId {
        let cell = self.cell();
        let count = self.m.b.nat_lit(count);
        self.m.replicate_of(cell, count, item)
    }

    /// `to_bytes(item)` with `item: of`.
    fn bytes_of(&mut self, of: TermId, item: TermId) -> TermId {
        let head = self.m.b.global(self.to_bytes);
        self.m.b.app(head, &[of, item])
    }

    /// `Ref(u64)`.
    fn address(&mut self) -> TermId {
        let head = self.m.b.global(self.ref_type);
        self.m.b.app(head, &[self.m.u64_ty])
    }

    /// The eight pieces of `of`, in order.
    fn pieces(&mut self, of: TermId) -> Vec<TermId> {
        (0..8).map(|k| self.piece(of, k)).collect()
    }

    /// `(low: Byte, high: u64)`: seven bytes of padding after the first.
    fn padded(&mut self) -> TermId {
        let low = self.m.b.binder(Mark::Many, "low", self.byte_ty);
        let high = self.m.b.binder(Mark::Many, "high", self.m.u64_ty);
        self.m.b.tuple_ty(&[low, high])
    }

    fn info(&self) -> CheckInfo {
        let store = &self.m.b.store;
        let signature = &self.m.b.signature;
        let positive_params = (0..signature.type_con_count())
            .map(|index| {
                let params = signature
                    .type_con(TypeConId::new(index))
                    .map_or(0, |decl| store.telescope_len(decl.params));
                vec![false; params as usize]
            })
            .collect();
        CheckInfo {
            positive_params,
            ..CheckInfo::default()
        }
    }

    /// What `Kept` says of the closed type `ty`, the closed `bytes` and the
    /// part `part`.
    fn keeps(&self, ty: TermId, bytes: TermId, part: TermId) -> Result<bool, Why> {
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let answer = eval(&mut kernel, &Env::new(), ty).and_then(|ty| {
            let bytes = eval(&mut kernel, &Env::new(), bytes)?;
            let part = eval(&mut kernel, &Env::new(), part)?;
            kept(&mut kernel, &Context::new(), (&ty, &bytes, &part), &[])
        });
        answer.map_err(|refusal| refusal.why)
    }
}

// ---- `Kept` -----------------------------------------------------------------------

/// The pieces of an address are a `u64`, but not the bytes of one: the
/// `u64` they make has bytes that are numbers, and the move writes no byte,
/// so the cell would keep the pieces. Its bytes would be read as numbers
/// after, by `as_full_bytes`. So at no part (`lang.md` 3.5, `Kept`).
#[test]
fn the_pieces_of_an_address_are_kept_as_an_integer_at_no_part() {
    let mut fx = Fx::new();
    let address = fx.address();
    let bytes = fx.bytes_of(address, fx.at);
    let (half, whole) = (fx.m.b.part(1, 2), fx.m.b.whole());
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(false));
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, whole), Ok(false));
    // At the type of the address they are its bytes.
    assert_eq!(fx.keeps(address, bytes, half), Ok(true));
    let pieces = fx.pieces(fx.at);
    let bytes = fx.list(&pieces);
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(false));
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, whole), Ok(false));
    assert_eq!(fx.keeps(address, bytes, half), Ok(true));
    assert_eq!(fx.keeps(address, bytes, whole), Ok(true));
}

/// A value with an empty cell in it may have the bytes of another: at
/// `Array(Array(u64, 1), 1)`, `[.Uninit]` and `[.Init([.Uninit])]` are both
/// eight bytes `.Uninit`. So the bytes of a value are kept as that value
/// where it is filled, and are read otherwise (`lang.md` 3.5, `Kept`).
#[test]
fn the_bytes_of_a_value_are_kept_as_it_where_it_is_filled() {
    let mut fx = Fx::new();
    let one = fx.m.b.nat_lit(1);
    let row = fx.m.b.array(fx.m.u64_ty, one);
    let one = fx.m.b.nat_lit(1);
    let ty = fx.m.b.array(row, one);
    let (half, whole) = (fx.m.b.part(1, 2), fx.m.b.whole());
    let word = fx.m.uninit_of(fx.m.u64_ty);
    let cell = fx.m.cell_of(fx.m.u64_ty);
    let inner = fx.m.list_ctors(cell, &[word]);
    let held = fx.m.init_of(row, inner);
    let outer_cell = fx.m.cell_of(row);
    let holed = fx.m.list_ctors(outer_cell, &[held]);
    let bytes = fx.bytes_of(ty, holed);
    assert_eq!(fx.keeps(ty, bytes, half), Ok(false));
    assert_eq!(fx.keeps(ty, bytes, whole), Ok(false));
    let empty = fx.m.uninit_of(row);
    let outer_cell = fx.m.cell_of(row);
    let none = fx.m.list_ctors(outer_cell, &[empty]);
    let bytes = fx.bytes_of(ty, none);
    assert_eq!(fx.keeps(ty, bytes, whole), Ok(false));
    let n = fx.m.b.u64_lit(7);
    let word = fx.m.init_of(fx.m.u64_ty, n);
    let cell = fx.m.cell_of(fx.m.u64_ty);
    let inner = fx.m.list_ctors(cell, &[word]);
    let held = fx.m.init_of(row, inner);
    let outer_cell = fx.m.cell_of(row);
    let full = fx.m.list_ctors(outer_cell, &[held]);
    let bytes = fx.bytes_of(ty, full);
    assert_eq!(fx.keeps(ty, bytes, half), Ok(true));
}

/// Numbers are the bytes of the integer they make, at any part. A full
/// byte that is not known to be a number may be a piece.
#[test]
fn numbers_are_kept_as_an_integer_below_part_one() {
    let mut fx = Fx::new();
    let half = fx.m.b.part(1, 2);
    let numbers: Vec<TermId> = (0..8).map(|n| fx.number(n)).collect();
    let bytes = fx.list(&numbers);
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(true));
    let item = fx.m.b.declare("word", fx.m.u64_ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(fx.m.u64_ty, item);
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(true));
    let full = fx.full();
    let bytes = fx.run(full, 8);
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(false));
}

/// A full byte of padding is not kept below part 1: the value it makes
/// has `.Uninit` there.
#[test]
fn a_full_byte_of_padding_is_kept_at_part_one_only() {
    let mut fx = Fx::new();
    let ty = fx.padded();
    let (half, whole) = (fx.m.b.part(1, 2), fx.m.b.whole());
    let numbers: Vec<TermId> = (0..16).map(|n| fx.number(n)).collect();
    let bytes = fx.list(&numbers);
    assert_eq!(fx.keeps(ty, bytes, half), Ok(false));
    assert_eq!(fx.keeps(ty, bytes, whole), Ok(true));
    let mut cells = vec![fx.number(1)];
    for _ in 0..7 {
        cells.push(fx.empty());
    }
    cells.extend((0..8).map(|n| fx.number(n)));
    let bytes = fx.list(&cells);
    assert_eq!(fx.keeps(ty, bytes, half), Ok(true));
}

/// A number whose value is not known is a number all the same: the bytes of
/// the integer it makes are those numbers (`lang.md` 3.5, `Kept`).
#[test]
fn a_number_not_known_is_kept_as_a_byte_of_an_integer() {
    let mut fx = Fx::new();
    let half = fx.m.b.part(1, 2);
    let x = fx.m.b.declare("x", fx.m.u64_ty);
    let x = fx.m.b.global(x);
    let head = fx.m.b.global(fx.number);
    let byte = fx.m.b.app(head, &[x]);
    let cell = fx.m.init_of(fx.byte_ty, byte);
    let bytes = fx.run(cell, 8);
    assert_eq!(fx.keeps(fx.m.u64_ty, bytes, half), Ok(true));
}

/// `contents(words)` is full, but where it is the first part of a list
/// nothing says how many cells it gives: the cells after it have no place,
/// and nothing is known of them (`lang.md` 3.5, "The bytes of an array").
/// Here the last cell is `.Uninit`.
#[test]
fn the_cells_after_contents_of_no_known_length_are_not_known() {
    let mut fx = Fx::new();
    let two = fx.m.b.nat_lit(2);
    let word = fx.m.u64_ty;
    let ty = fx.m.b.array(word, two);
    let words = fx.m.list_of(word);
    let words = fx.m.b.declare("words", words);
    let words = fx.m.b.global(words);
    let cells = fx.m.cells_of(word, words);
    let pair = fx.two_words();
    let half = fx.m.b.part(1, 2);
    // Alone, `contents(words)` is every cell of the array.
    let bytes = fx.bytes_of(ty, cells);
    assert_eq!(fx.keeps(pair, bytes, half), Ok(true));
    let empty = fx.m.uninit_of(word);
    let cell = fx.m.cell_of(word);
    let last = fx.m.list_ctors(cell, &[empty]);
    let head = fx.m.b.global(fx.append);
    let holed = fx.m.b.app(head, &[cell, cells, last]);
    let bytes = fx.bytes_of(ty, holed);
    assert_eq!(fx.keeps(pair, bytes, half), Ok(false));
}
