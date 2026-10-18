//! Whether bytes are a value of a type, by the rules of `lang.md` 3.5: the
//! type says what each of its bytes has to be, and the bytes are read as far
//! as they are written.

use lus_core::check::CheckInfo;
use lus_core::ids::{CtorId, GlobalId, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::Kernel;
use lus_kernel::Why;
use lus_kernel::eval::eval;
use lus_kernel::typing::Context;
use lus_kernel::valid::{kept, valid};
use lus_kernel::value::Env;

/// The declarations the rules name: `Byte`, `Ref`, `piece`, `append` and
/// `to_bytes`, with a byte, an address and a list of bytes nothing is known
/// of.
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
        let other = b.declare("other", address);
        let other = b.global(other);
        let bytes = b.app(list, &[byte_ty]);
        let values = b.declare("values", bytes);
        let values = b.global(values);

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

    /// `.Init(number(n))`.
    fn number(&mut self, n: u64) -> TermId {
        let head = self.m.b.global(self.number);
        let n = self.m.b.u64_lit(n);
        let byte = self.m.b.app(head, &[n]);
        self.m.init_of(self.byte_ty, byte)
    }

    /// The eight bytes of a tag that holds `n`, lowest byte first.
    fn tag(&mut self, n: u64) -> TermId {
        let cells: Vec<TermId> = n
            .to_le_bytes()
            .into_iter()
            .map(|byte| self.number(u64::from(byte)))
            .collect();
        self.list(&cells)
    }

    /// A type of no parameter whose constructors have those fields, each
    /// in the program, and its constructors.
    fn variants(&mut self, name: &str, ctors: &[&[TermId]]) -> (TermId, Vec<CtorId>) {
        let ty = self.m.b.declare_type(name, &[], &[]);
        let mut made = Vec::new();
        for (number, fields) in ctors.iter().enumerate() {
            let binders: Vec<_> = fields
                .iter()
                .enumerate()
                .map(|(at, &field)| self.m.b.binder(Mark::Many, &format!("f{at}"), field))
                .collect();
            made.push(
                self.m
                    .b
                    .declare_ctor(ty, &format!("c{number}"), &binders, &[]),
            );
        }
        (self.m.b.type_con(ty), made)
    }

    /// The constructor `ctor` on `fields`.
    fn made(&mut self, ctor: CtorId, fields: &[TermId]) -> TermId {
        let head = self.m.b.ctor(ctor);
        if fields.is_empty() {
            head
        } else {
            self.m.b.app(head, fields)
        }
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

    /// `Filled: function (T: Type, value: T) -> 0 Type`, declared once.
    fn filled_former(&mut self) -> GlobalId {
        if let Some(id) = self.m.b.signature.builtins().filled {
            return id;
        }
        let sort = self.m.b.sort();
        let t = self.m.b.erased("T", sort);
        let of = self.m.b.var(0);
        let value = self.m.b.erased("value", of);
        let zero = self.m.b.sort_of(SortClass::Zero);
        let ty = self.m.b.pi(&[t, value], zero);
        let id =
            self.m
                .b
                .declare_global("Filled", ty, None, Unfold::Transparent, GlobalKind::Extern);
        self.m.b.signature.builtins_mut().filled = Some(id);
        id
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

/// A `Ref(T)` read from the pieces of the address of a `u64` keeps the
/// bound of a `Ref` where a cell of `T` is no larger than a `u64`. At a
/// larger type the bound is owed, and nothing here proves it.
#[test]
fn the_pieces_of_an_address_are_an_address_of_a_cell_no_larger() {
    let mut fx = Fx::new();
    let pieces = fx.pieces(fx.at);
    let bytes = fx.list(&pieces);
    let head = fx.m.b.global(fx.ref_type);
    let small = fx.m.b.app(head, &[fx.byte_ty]);
    fx.yes(small, bytes);
    let two = fx.two_words();
    let head = fx.m.b.global(fx.ref_type);
    let large = fx.m.b.app(head, &[two]);
    fx.no(large, bytes);
    // The same of the address a type of one word holds.
    let (link, _) = fx.variants("Link", &[&[], &[large]]);
    fx.no(link, bytes);
    let (link, _) = fx.variants("Near", &[&[], &[small]]);
    fx.yes(link, bytes);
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

// ---- `Filled` ------------------------------------------------------------------

impl Fx {
    /// What `Filled` says of the closed `value` of the closed type `ty`,
    /// with the closed hypotheses `facts`.
    fn filled(&self, ty: TermId, value: TermId, facts: &[TermId]) -> Result<bool, Why> {
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let answer = eval(&mut kernel, &Env::new(), ty).and_then(|ty| {
            let value = eval(&mut kernel, &Env::new(), value)?;
            let mut known = Vec::new();
            for &fact in facts {
                known.push(eval(&mut kernel, &Env::new(), fact)?);
            }
            lus_kernel::filled::filled(&mut kernel, &Context::new(), &ty, &value, &known)
        });
        answer.map_err(|refusal| refusal.why)
    }
}

/// An array is the list of the contents of its cells (`lang.md` 2.10): it is
/// filled when every cell is `.Init`, and an array nothing wrote, or one
/// whose cells are not written out, is not, unless a fact says it.
#[test]
fn an_array_is_filled_where_every_cell_is_full() {
    let mut fx = Fx::new();
    let two = fx.m.b.nat_lit(2);
    let ty = fx.m.b.array(fx.byte_ty, two);
    let (full, empty) = (fx.full(), fx.empty());
    let written = fx.list(&[full, full]);
    assert_eq!(fx.filled(ty, written, &[]), Ok(true));
    let holed = fx.list(&[full, empty]);
    assert_eq!(fx.filled(ty, holed, &[]), Ok(false));
    let nothing = fx.run(empty, 2);
    assert_eq!(fx.filled(ty, nothing, &[]), Ok(false));
    let cells = fx.m.b.declare("cells", ty);
    let cells = fx.m.b.global(cells);
    assert_eq!(fx.filled(ty, cells, &[]), Ok(false));
    // `Filled(cells)` in scope says it.
    let former = fx.filled_former();
    let head = fx.m.b.global(former);
    let fact = fx.m.b.app(head, &[ty, cells]);
    assert_eq!(fx.filled(ty, cells, &[fact]), Ok(true));
    // A type with no array: every value.
    assert_eq!(fx.filled(fx.byte_ty, fx.a, &[]), Ok(true));
    // A record that holds the array, not written out, is not; written out
    // with full cells, it is.
    let low = fx.m.b.binder(Mark::Many, "low", fx.m.u64_ty);
    let rest = fx.m.b.binder(Mark::Many, "rest", ty);
    let record = fx.m.b.tuple_ty(&[low, rest]);
    let item = fx.m.b.declare("item", record);
    let item = fx.m.b.global(item);
    assert_eq!(fx.filled(record, item, &[]), Ok(false));
}

// ---- records and arrays -------------------------------------------------------

/// An array in a value is the list of the contents of its cells: the bytes
/// of one that is not written are not known to be full, an `.Uninit` cell
/// is empty bytes, and an `.Init` cell is the bytes of its value.
#[test]
fn the_bytes_of_an_array_are_those_of_the_contents_of_its_cells() {
    let mut fx = Fx::new();
    let eight = fx.m.b.nat_lit(8);
    let ty = fx.m.b.array(fx.byte_ty, eight);
    let cells = fx.m.b.declare("cells", ty);
    let cells = fx.m.b.global(cells);
    let bytes = fx.bytes_of(ty, cells);
    fx.no(fx.m.u64_ty, bytes);
    // At its own type it is its bytes.
    fx.yes(ty, bytes);
    let (full, empty) = (fx.full(), fx.empty());
    let written = fx.run(full, 8);
    let bytes = fx.bytes_of(ty, written);
    fx.yes(fx.m.u64_ty, bytes);
    let left = fx.run(full, 7);
    let right = fx.list(&[empty]);
    let holed = fx.append(left, right);
    let bytes = fx.bytes_of(ty, holed);
    fx.no(fx.m.u64_ty, bytes);
    // In a field of a record that is not taken apart.
    let low = fx.m.b.binder(Mark::Many, "low", fx.m.u64_ty);
    let rest = fx.m.b.binder(Mark::Many, "rest", ty);
    let record = fx.m.b.tuple_ty(&[low, rest]);
    let item = fx.m.b.declare("item", record);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(record, item);
    let two = fx.two_words();
    fx.no(two, bytes);
}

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

/// `Tagged = type { c0, c1(f0: u64) }`: the tag in bytes 0 to 8, the field
/// of `c1` in bytes 8 to 16.
fn tagged(fx: &mut Fx) -> (TermId, Vec<CtorId>) {
    let word = fx.m.u64_ty;
    fx.variants("Tagged", &[&[], &[word]])
}

#[test]
fn the_tag_chooses_the_constructor_whose_fields_are_read() {
    let mut fx = Fx::new();
    let (ty, _) = tagged(&mut fx);
    let (full, empty) = (fx.full(), fx.empty());
    // The fields of the constructor the tag names are `Valid`.
    let tag = fx.tag(1);
    let field = fx.run(full, 8);
    let bytes = fx.append(tag, field);
    fx.yes(ty, bytes);
    let tag = fx.tag(1);
    let field = fx.run(empty, 8);
    let bytes = fx.append(tag, field);
    fx.no(ty, bytes);
    // What the largest constructor has past a smaller one is free.
    let tag = fx.tag(0);
    let field = fx.run(empty, 8);
    let bytes = fx.append(tag, field);
    fx.yes(ty, bytes);
    // The size is that of the type, whatever the constructor.
    let bytes = fx.tag(0);
    fx.no(ty, bytes);
}

#[test]
fn a_number_no_constructor_has_is_no_tag() {
    let mut fx = Fx::new();
    let (ty, _) = tagged(&mut fx);
    let full = fx.full();
    for number in [2, 1 << 8, 1 << 56, u64::MAX] {
        let tag = fx.tag(number);
        let field = fx.run(full, 8);
        let bytes = fx.append(tag, field);
        fx.no(ty, bytes);
    }
}

/// Bytes that are full and whose numbers are not known choose no
/// constructor, and neither do the pieces of an address.
#[test]
fn the_tag_is_read_from_closed_numbers() {
    let mut fx = Fx::new();
    let (ty, _) = tagged(&mut fx);
    let full = fx.full();
    let bytes = fx.run(full, 16);
    fx.no(ty, bytes);
    let tag = fx.pieces(fx.at);
    let tag = fx.list(&tag);
    let field = fx.run(full, 8);
    let bytes = fx.append(tag, field);
    fx.no(ty, bytes);
    // One byte of the tag that is not known is enough.
    let mut cells: Vec<TermId> = (0..7).map(|_| fx.number(0)).collect();
    cells.push(full);
    let tag = fx.list(&cells);
    let field = fx.run(full, 8);
    let bytes = fx.append(tag, field);
    fx.no(ty, bytes);
}

#[test]
fn the_fields_of_each_constructor_are_a_struct_of_their_own() {
    // `c1(f0: Byte)` and `c2(f0: Ref(u64))` both start at byte 8.
    let mut fx = Fx::new();
    let address = fx.address();
    let (ty, _) = fx.variants("Shape", &[&[], &[fx.byte_ty], &[address]]);
    let (full, empty) = (fx.full(), fx.empty());
    let tag = fx.tag(1);
    let field = fx.list(&[full]);
    let padding = fx.run(empty, 7);
    let rest = fx.append(field, padding);
    let bytes = fx.append(tag, rest);
    fx.yes(ty, bytes);
    let tag = fx.tag(2);
    let field = fx.pieces(fx.at);
    let field = fx.list(&field);
    let bytes = fx.append(tag, field);
    fx.yes(ty, bytes);
    let tag = fx.tag(2);
    let field = fx.run(full, 8);
    let bytes = fx.append(tag, field);
    fx.no(ty, bytes);
    // A type with a tag in a field of a record, after its padding.
    let low = fx.m.b.binder(Mark::Many, "low", fx.byte_ty);
    let high = fx.m.b.binder(Mark::Many, "high", ty);
    let record = fx.m.b.tuple_ty(&[low, high]);
    let first = fx.list(&[full]);
    let padding = fx.run(empty, 7);
    let tag = fx.tag(0);
    let free = fx.run(empty, 8);
    let rest = fx.append(tag, free);
    let rest = fx.append(padding, rest);
    let bytes = fx.append(first, rest);
    fx.yes(record, bytes);
}

/// No bytes give a field that is erased, so no bytes choose its
/// constructor. The other one is chosen as ever.
#[test]
fn a_constructor_with_an_erased_field_is_chosen_by_no_bytes() {
    // `Decided = * type { no, yes(ghost: 0 Byte) }`: with no `*` it is of
    // class `0`, and has no byte.
    let mut fx = Fx::new();
    let ty =
        fx.m.b
            .declare_type_of("Decided", &[], &[], Some(lus_core::ids::Class::Many));
    let no = fx.m.b.declare_ctor(ty, "no", &[], &[]);
    let ghost = fx.m.b.erased("ghost", fx.byte_ty);
    let _ = fx.m.b.declare_ctor(ty, "yes", &[ghost], &[]);
    let ty = fx.m.b.type_con(ty);
    let bytes = fx.tag(0);
    fx.yes(ty, bytes);
    let bytes = fx.tag(1);
    fx.no(ty, bytes);
    // The bytes of a value that computes to the other constructor are read.
    let item = fx.made(no, &[]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(ty, bytes);
    let item = fx.m.b.declare("decided", ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(ty, item);
    fx.no(ty, bytes);
}

// ---- the one-word shape -------------------------------------------------------

#[test]
fn a_type_of_one_word_is_one_address_or_zero() {
    let mut fx = Fx::new();
    let address = fx.address();
    let (ty, _) = fx.variants("Link", &[&[], &[address]]);
    let bytes = fx.pieces(fx.at);
    let bytes = fx.list(&bytes);
    fx.yes(ty, bytes);
    let zero = fx.number(0);
    let bytes = fx.run(zero, 8);
    fx.yes(ty, bytes);
    // No other number is, and no full bytes are.
    let bytes = fx.tag(1);
    fx.no(ty, bytes);
    let full = fx.full();
    let bytes = fx.run(full, 8);
    fx.no(ty, bytes);
    let empty = fx.empty();
    let bytes = fx.run(empty, 8);
    fx.no(ty, bytes);
    // The pieces of two addresses are no address.
    let mut mixed = fx.pieces(fx.at);
    mixed[3] = fx.piece(fx.other, 3);
    let bytes = fx.list(&mixed);
    fx.no(ty, bytes);
}

#[test]
fn the_bytes_of_a_value_of_one_word_are_its_address_or_zero() {
    let mut fx = Fx::new();
    let address = fx.address();
    let (ty, ctors) = fx.variants("Link", &[&[], &[address]]);
    let word = fx.m.u64_ty;
    // With the address: its eight pieces.
    let item = fx.made(ctors[1], &[fx.at]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(address, bytes);
    fx.yes(word, bytes);
    // With none: eight zeros, which are no address.
    let item = fx.made(ctors[0], &[]);
    let bytes = fx.bytes_of(ty, item);
    fx.no(address, bytes);
    fx.yes(word, bytes);
    fx.yes(ty, bytes);
    // A value that computes to neither is eight full bytes.
    let item = fx.m.b.declare("link", ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(ty, item);
    fx.no(address, bytes);
    fx.yes(word, bytes);
    fx.yes(ty, bytes);
    // The bytes of an address are a value of the type.
    let bytes = fx.bytes_of(address, fx.at);
    fx.yes(ty, bytes);
}

// ---- `to_bytes` of a value whose type has a tag -------------------------------

#[test]
fn the_bytes_of_a_constructor_are_its_number_and_its_fields() {
    let mut fx = Fx::new();
    let (ty, ctors) = tagged(&mut fx);
    let two = fx.two_words();
    let five = fx.m.b.u64_lit(5);
    let item = fx.made(ctors[1], &[five]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(ty, bytes);
    fx.yes(two, bytes);
    // Every byte past the tag of a constructor with no field is `.Uninit`.
    let item = fx.made(ctors[0], &[]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(ty, bytes);
    fx.no(two, bytes);
    // The tag is closed numbers: the bytes are a value of another type
    // with a tag where that number is a constructor whose fields they give.
    let (other, made) = fx.variants("Other", &[&[fx.byte_ty], &[], &[]]);
    fx.no(other, bytes);
    let item = fx.made(ctors[1], &[five]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(other, bytes);
    let item = fx.made(made[2], &[]);
    let bytes = fx.bytes_of(other, item);
    fx.no(ty, bytes);
}

/// Where the value does not compute to a constructor, no rule reads its
/// bytes at another type. At its own type they are a value as ever.
#[test]
fn the_bytes_of_a_value_that_is_no_constructor_are_not_read() {
    let mut fx = Fx::new();
    let (ty, _) = tagged(&mut fx);
    let two = fx.two_words();
    let item = fx.m.b.declare("item", ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(ty, bytes);
    fx.no(two, bytes);
    let sixteen = fx.m.b.nat_lit(16);
    let raw = fx.m.b.array(fx.byte_ty, sixteen);
    fx.no(raw, bytes);
}

/// A field that is an address keeps its pieces through a constructor.
#[test]
fn an_address_in_a_constructor_keeps_its_pieces() {
    let mut fx = Fx::new();
    let address = fx.address();
    let (ty, ctors) = fx.variants("Shape", &[&[], &[fx.byte_ty], &[address]]);
    let first = fx.m.b.binder(Mark::Many, "first", fx.m.u64_ty);
    let second = fx.m.b.binder(Mark::Many, "second", address);
    let record = fx.m.b.tuple_ty(&[first, second]);
    let item = fx.made(ctors[2], &[fx.at]);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(record, bytes);
    let item = fx.made(ctors[1], &[fx.a]);
    let bytes = fx.bytes_of(ty, item);
    fx.no(record, bytes);
}

/// A field that is erased has no bytes: the bytes of a value that holds one
/// are those of its other fields, at any type but its own.
#[test]
fn an_erased_field_of_a_value_has_no_bytes() {
    let mut fx = Fx::new();
    let word = fx.m.u64_ty;
    let held = fx.m.b.binder(Mark::Many, "held", word);
    let ghost = fx.m.b.erased("ghost", fx.byte_ty);
    let ty = fx.m.b.tuple_ty(&[held, ghost]);
    let item = fx.m.b.declare("proved", ty);
    let item = fx.m.b.global(item);
    let bytes = fx.bytes_of(ty, item);
    fx.yes(word, bytes);
    fx.no(ty, bytes);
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
    fx.yes(ty, bytes);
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
    fx.yes(fx.m.u64_ty, bytes);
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
    fx.yes(pair, bytes);
    assert_eq!(fx.keeps(pair, bytes, half), Ok(true));
    let empty = fx.m.uninit_of(word);
    let cell = fx.m.cell_of(word);
    let last = fx.m.list_ctors(cell, &[empty]);
    let head = fx.m.b.global(fx.append);
    let holed = fx.m.b.app(head, &[cell, cells, last]);
    let bytes = fx.bytes_of(ty, holed);
    fx.no(pair, bytes);
    assert_eq!(fx.keeps(pair, bytes, half), Ok(false));
}
