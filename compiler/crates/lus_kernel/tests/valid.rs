//! Whether bytes are a value of a type, by the rules of `lang.md` 3.5: the
//! type says what each of its bytes has to be, and the bytes are read as far
//! as they are written.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::eval::eval;
use lus_kernel::typing::Context;
use lus_kernel::valid::valid;
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Why};

/// The declarations the rules name: `Byte`, `Ref`, `piece`, `append` and
/// `to_bytes`, with a byte, an address and a list of bytes nothing is known
/// of.
struct Fx {
    m: Memory,
    byte_ty: TermId,
    ref_type: GlobalId,
    piece: GlobalId,
    append: GlobalId,
    to_bytes: GlobalId,
    /// `a: Byte`.
    a: TermId,
    /// `at: Ref(u64)`.
    at: TermId,
    /// `other: Ref(u64)`.
    other: TermId,
    /// `values: List(Byte)`.
    values: TermId,
}

impl Fx {
    fn new() -> Fx {
        let mut m = Memory::new();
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
        let other = b.declare("other", address);
        let other = b.global(other);
        let bytes = b.app(list, &[byte_ty]);
        let values = b.declare("values", bytes);
        let values = b.global(values);

        let builtins = b.signature.builtins_mut();
        builtins.byte = Some(byte);
        builtins.ref_type = Some(ref_type);
        builtins.byte_piece = Some(piece);
        builtins.append = Some(append);
        builtins.to_bytes = Some(to_bytes);
        Fx {
            m,
            byte_ty,
            ref_type,
            piece,
            append,
            to_bytes,
            a,
            at,
            other,
            values,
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

    /// `append(left, right)`.
    fn append(&mut self, left: TermId, right: TermId) -> TermId {
        let cell = self.cell();
        let head = self.m.b.global(self.append);
        self.m.b.app(head, &[cell, left, right])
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

    /// What the judgment says of the closed type `ty` and the closed `bytes`.
    fn judge(&self, ty: TermId, bytes: TermId) -> Result<bool, Why> {
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let answer = eval(&mut kernel, &Env::new(), ty).and_then(|ty| {
            let bytes = eval(&mut kernel, &Env::new(), bytes)?;
            valid(&mut kernel, &Context::new(), &ty, &bytes, &[])
        });
        answer.map_err(|refusal| refusal.why)
    }

    fn yes(&self, ty: TermId, bytes: TermId) {
        assert_eq!(self.judge(ty, bytes), Ok(true));
    }

    fn no(&self, ty: TermId, bytes: TermId) {
        assert_eq!(self.judge(ty, bytes), Ok(false));
    }
}

// ---- an integer type and `Byte` -----------------------------------------------

#[test]
fn bytes_that_are_full_are_an_integer() {
    let mut fx = Fx::new();
    let full = fx.full();
    let bytes = fx.run(full, 8);
    fx.yes(fx.m.u64_ty, bytes);
    // A piece of an address is full: an integer read from it is a number.
    let pieces = fx.pieces(fx.at);
    let bytes = fx.list(&pieces);
    fx.yes(fx.m.u64_ty, bytes);
}

#[test]
fn an_empty_byte_is_no_byte_of_an_integer() {
    let mut fx = Fx::new();
    let (full, empty) = (fx.full(), fx.empty());
    let left = fx.run(full, 7);
    let right = fx.list(&[empty]);
    let bytes = fx.append(left, right);
    fx.no(fx.m.u64_ty, bytes);
}

#[test]
fn a_list_that_is_short_or_long_is_no_value() {
    let mut fx = Fx::new();
    let full = fx.full();
    let short = fx.run(full, 7);
    fx.no(fx.m.u64_ty, short);
    let long = fx.run(full, 9);
    fx.no(fx.m.u64_ty, long);
}

#[test]
fn one_full_byte_is_a_byte() {
    let mut fx = Fx::new();
    let (full, empty) = (fx.full(), fx.empty());
    let bytes = fx.list(&[full]);
    fx.yes(fx.byte_ty, bytes);
    let bytes = fx.list(&[empty]);
    fx.no(fx.byte_ty, bytes);
}

// ---- `Ref(T)` -----------------------------------------------------------------

#[test]
fn the_eight_pieces_of_one_address_in_order_are_an_address() {
    let mut fx = Fx::new();
    let address = fx.address();
    let pieces = fx.pieces(fx.at);
    let bytes = fx.list(&pieces);
    fx.yes(address, bytes);
}

#[test]
fn pieces_out_of_order_or_of_two_addresses_are_no_address() {
    let mut fx = Fx::new();
    let address = fx.address();
    let mut swapped = fx.pieces(fx.at);
    swapped.swap(0, 1);
    let bytes = fx.list(&swapped);
    fx.no(address, bytes);
    let mut mixed = fx.pieces(fx.at);
    mixed[5] = fx.piece(fx.other, 5);
    let bytes = fx.list(&mixed);
    fx.no(address, bytes);
}

/// No list of numbers is an address: a byte that is full and no piece is
/// not read at a `Ref`.
#[test]
fn full_bytes_are_no_address() {
    let mut fx = Fx::new();
    let address = fx.address();
    let full = fx.full();
    let bytes = fx.run(full, 8);
    fx.no(address, bytes);
}

// ---- records and arrays -------------------------------------------------------

#[test]
fn the_bytes_of_padding_are_free() {
    let mut fx = Fx::new();
    let ty = fx.padded();
    let (full, empty) = (fx.full(), fx.empty());
    let first = fx.list(&[full]);
    let padding = fx.run(empty, 7);
    let last = fx.run(full, 8);
    let rest = fx.append(padding, last);
    let bytes = fx.append(first, rest);
    fx.yes(ty, bytes);
}

#[test]
fn an_empty_byte_in_a_field_is_no_record() {
    let mut fx = Fx::new();
    let ty = fx.padded();
    let (full, empty) = (fx.full(), fx.empty());
    let first = fx.run(full, 15);
    let last = fx.list(&[empty]);
    let bytes = fx.append(first, last);
    fx.no(ty, bytes);
}

/// No bytes give a field that is erased.
#[test]
fn a_record_with_an_erased_field_is_no_type_of_bytes() {
    let mut fx = Fx::new();
    let low = fx.m.b.binder(Mark::Many, "low", fx.byte_ty);
    let ghost = fx.m.b.erased("ghost", fx.byte_ty);
    let ty = fx.m.b.tuple_ty(&[low, ghost]);
    let full = fx.full();
    let bytes = fx.list(&[full]);
    fx.no(ty, bytes);
}

#[test]
fn the_bytes_of_each_element_are_read_at_its_type() {
    let mut fx = Fx::new();
    let two = fx.m.b.nat_lit(2);
    let address = fx.address();
    let ty = fx.m.b.array(address, two);
    let mut items = fx.pieces(fx.at);
    items.extend(fx.pieces(fx.other));
    let bytes = fx.list(&items);
    fx.yes(ty, bytes);
    // The second element starts at byte 8: pieces 0 to 7 again.
    let mut items = fx.pieces(fx.at);
    let full = fx.full();
    items.extend(vec![full; 8]);
    let bytes = fx.list(&items);
    fx.no(ty, bytes);
}

// ---- `to_bytes` ---------------------------------------------------------------

/// The bytes of a value are a value of its type, whatever the type is: a
/// declared type with no layout here is one.
#[test]
fn the_bytes_of_a_value_are_valid_at_its_type() {
    let mut fx = Fx::new();
    let item = fx.m.b.declare("item", fx.m.heap_ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(fx.m.heap_ty, item);
    fx.yes(fx.m.heap_ty, bytes);
}

/// At another type they are read by the layout of the type of the value:
/// the bytes of an address are its pieces, and its padding is `.Uninit`.
#[test]
fn the_bytes_of_a_value_are_read_at_another_type() {
    let mut fx = Fx::new();
    let address = fx.address();
    let bytes = fx.bytes_of(address, fx.at);
    fx.yes(fx.m.u64_ty, bytes);
    let padded = fx.padded();
    let item = fx.m.b.declare("item", padded);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(padded, item);
    let sixteen = fx.m.b.nat_lit(16);
    let ty = fx.m.b.array(fx.byte_ty, sixteen);
    fx.no(ty, bytes);
}

// ---- a length that is no number -----------------------------------------------

/// `contents(values)` is full at every byte, but nothing says how many they
/// are: the length the hole owes first is not decided.
#[test]
fn a_stretch_of_no_known_length_is_not_decided() {
    let mut fx = Fx::new();
    let bytes = fx.m.cells_of(fx.byte_ty, fx.values);
    fx.no(fx.m.u64_ty, bytes);
}

/// Bytes nothing says are full are not read.
#[test]
fn a_list_nothing_is_known_of_is_not_read() {
    let mut fx = Fx::new();
    let cell = fx.cell();
    let list = fx.m.list_of(cell);
    let cells = fx.m.b.declare("cells", list);
    let cells = fx.m.b.global(cells);
    fx.no(fx.m.u64_ty, cells);
}

// ---- a `type` with a tag ------------------------------------------------------

#[test]
fn a_type_with_a_tag_is_not_read_yet() {
    let mut fx = Fx::new();
    let tagged = fx.m.b.declare_type("Tagged", &[], &[]);
    let _ = fx.m.b.declare_ctor(tagged, "None", &[], &[]);
    let held = fx.m.b.binder(Mark::Many, "held", fx.m.u64_ty);
    let _ = fx.m.b.declare_ctor(tagged, "Some", &[held], &[]);
    let ty = fx.m.b.type_con(tagged);
    let full = fx.full();
    let bytes = fx.run(full, 16);
    assert_eq!(fx.judge(ty, bytes), Err(Why::NotBuilt));
}
