# Sum layout: how compilers lay out tagged unions, and what Luminus may do

This note collects how Rust, Swift, Zig and OCaml lay out sum types, why each
trick is sound in its language, and what carries over to Luminus. The last
part asks whether Luminus can use values that a proof rules out, which no
other language here can.

Sources were read at the current `master` of `rust-lang/rust` and `main` of
`swiftlang/swift`. Paths are relative to those repositories. Where a claim
rests on memory and not on a file read here, it says so.

## 1. Rust

### 1.1 What a niche is

`compiler/rustc_abi/src/lib.rs`:

```rust
pub struct Niche {
    pub offset: Size,          // where the scalar lies in the type
    pub value: Primitive,      // its machine type: Int(width, signed), Pointer, Float
    pub valid_range: WrappingRange,  // start..=end, may wrap around the maximum
}
```

A niche is one scalar inside a type whose valid values do not fill its bit
width. Every value outside `valid_range` is a bit pattern that no value of the
type ever has. `Niche::available` counts them: the length of
`end+1 .. start`, wrapping, masked to the width.

The niche comes from `Scalar::Initialized { value, valid_range }`, the layout
of a scalar. `Niche::from_scalar` makes a niche only when `available > 0`.
A `Scalar::Union` (a scalar that may be uninitialised) has no niche.

Why it works: the compiler knows that every value of the type, in every
place, has that scalar in its valid range. Producing a value outside it is
undefined behaviour ("producing an invalid value", Rust Reference, Behavior
considered undefined). So the outside values are free to mean something else.

### 1.2 The niche of a struct

`layout_of_univariant_biased` in `compiler/rustc_abi/src/layout.rs` walks the
fields in memory order. For each field with a `largest_niche` it keeps the
one with the most available values, and shifts its offset by the field's
offset. A struct exposes one niche only: the largest among its fields, at any
depth. An array exposes the niche of its element when its count is not zero
(`layout_of_array_like`). A union exposes none (`layout_of_union` sets
`largest_niche: None`).

Since Rust 1.71 (PR #108106), when the niche of the first layout lies
neither at the start nor at the end, the struct is laid out a second time
with niche-bearing fields sorted towards the end (`NicheBias`), and the one
whose niche is closer to an edge wins. The reason is the multi-variant
encoding below: other variants pack into the bytes around the niche. This
needs field reordering, which `repr(Rust)` allows and Luminus does not: a
Luminus record is a C struct in declaration order (`lang.md` 5).

### 1.3 `reserve`

`Niche::reserve(count)` takes `count` values out of the invalid range and
returns `(niche_start, new_scalar)`. The new scalar has a valid range that is
wider by `count`, so the enum built on top has a smaller niche left for the
next enclosing enum. It grows the range at whichever end is cheaper:

- For `count == 1` it takes the free value closest to zero, read as signed.
  So `Option<&T>` uses 0. A range `0..=22` takes `-1` (all ones), at
  distance 1, before `23`. `Option<char>` takes `-1` too, not `0x110000`;
  the comment says this matches clang's `WEOF`. (`bool` is excepted by a
  FIXME: `Option<bool>` uses 2.)
- For larger counts it avoids crossing zero where it can.

Why it composes: the enum's own niche scalar is the old one with a wider
valid range. An outer enum sees fewer free values, never a conflict.

### 1.4 The two candidate layouts of an enum

`layout_of_enum` in `compiler/rustc_abi/src/layout.rs` builds two layouts and
keeps one.

**Niche-filling candidate** (`calculate_niche_filling_layout`):

1. Off for `repr(C)` and `repr(int)` (`ReprOptions::inhibit_enum_layout_opt`)
   and for fewer than two variants.
2. Each variant is laid out as a struct on its own, with no tag.
3. The *largest variant by size* becomes `untagged_variant`. Only its
   `largest_niche` is tried; niches of other variants are ignored.
4. `niche_variants` is the range of variant indices from the first to the
   last variant that needs a discriminant. A variant does not need one if it
   is the untagged one or is *absent*: uninhabited with only 1-ZST fields
   (`fn absent`). The range may contain the untagged variant; its value is
   then dead.
5. `reserve(count)` with `count = last - start + 1`. Fail if the niche is
   too small.
6. Every other variant must fit *entirely before* the niche
   (`size <= niche_offset`) or *entirely after* it, at
   `(niche_offset + niche_size).align_to(variant_align)`, within the size of
   the largest variant. If one does not fit, there is no niche layout. This
   is the "niche in multiple variants" change, PR #94075, released in Rust
   1.65 (RELEASES.md, "Use niche-filling optimization even when multiple
   variants have data"). Before it, every other variant had to be zero-sized.
7. The size is the largest variant's size, aligned to the largest alignment.

**Tagged candidate** (`TagEncoding::Direct`): a tag at offset 0, and each
variant laid out as a struct with `StructKind::Prefixed(tag_size,
prefix_align)`. Each variant has its own field offsets, and rustc reorders
the fields of each variant on its own. The fields of all variants do not
start at one shared offset.

### 1.5 Choosing between them

End of `layout_of_enum`:

```rust
match (tl.size.cmp(&nl.size), niche_size(&tl).cmp(&niche_size(&nl))) {
    (Greater, _) => nl,      // niche layout strictly smaller
    (Equal, Less) => nl,     // same size, niche layout leaves a larger niche
    _ => tl,                 // otherwise tagged: "simpler codegen"
}
```

The smaller wins. On a tie in size, the one with more free values left for
an enclosing enum wins. On a full tie, the tagged layout wins because its
discriminant read is a plain load.

### 1.6 Tag width and placement

`discr_range_of_repr` (`compiler/rustc_middle/src/ty/layout.rs`) picks the
smallest integer that holds every discriminant of an inhabited variant,
unsigned preferred. For `repr(Rust)` the floor is `I8`; for `repr(C)` it is
the C `int` size of the target (`c_enum_min_size`). An explicit `repr(u8)`
etc. fixes it.

Then, for `repr(Rust)` only, `layout_of_enum` *widens* the tag to the
smallest alignment among the first fields of the variants (`start_align`),
when that is larger. The comment says why: a wider tag fills what would be
padding, so LLVM knows those bytes and does not copy padding with unaligned
loads and stores. So `enum { A(u32), B(u32), C(u32) }` has a `u32` tag at
offset 0 and its field at 4: 8 bytes.

The tag of a tagged layout gets the valid range of the discriminants in use
(`WrappingRange::smallest_range_containing`). Its other values are the
enum's `largest_niche`, at offset 0 (`Niche::from_scalar(dl, Size::ZERO,
tag)`). That is how a tag's unused values serve an enclosing enum. This holds
for `repr(C)` and `repr(u8)` enums too: they switch off niche filling inside
themselves, but their tag still exports a niche.

### 1.7 Reading a niche-encoded discriminant

The documentation of `TagEncoding::Niche` in `rustc_abi/src/lib.rs` and
`codegen_get_discr` in `compiler/rustc_codegen_ssa/src/mir/operand.rs`:

- To write variant `i != untagged_variant`, store
  `(i - niche_variants.start).wrapping_add(niche_start)`, truncated to the
  niche's width (`codegen_set_discr` in `mir/place.rs`). The untagged
  variant stores nothing extra: its own field is the tag.
- To read: load the niche scalar (a pointer goes through `ptrtoint`), then

  ```
  relative = tag - niche_start              (wrapping)
  is_niche = relative <= (niche_variants.last - niche_variants.start)   (unsigned)
  discr    = is_niche ? relative + niche_variants.start : untagged_variant
  ```

- With one niche variant this is `tag == niche_start`: one compare.
- When the valid range does not wrap, the test becomes one compare against
  the end of the range (`tag >= niche_start` or `tag <= niche_end`).
- At `-O` it adds `assume(tag != impossible)` for the dead value of the
  untagged variant when it lies inside `niche_variants`.
- The load carries LLVM `!range` metadata or a `range` parameter attribute
  with the valid range. That is what lets LLVM fold the decode.

### 1.8 Soundness

**`&mut` to a field of the untagged variant.** Given `&mut Option<&T>`,
`if let Some(r) = x { *r = ... }` writes through `&mut &T` straight into the
niche bytes. This is sound because every write through `&mut T` stores a
valid `T`: a typed store of an invalid value is undefined behaviour already.
So the niche field never holds a niche value while the enum says "untagged",
whoever holds the `&mut`. The argument rests on the *type* of the field: the
validity invariant of `T` is known to every writer, safe or unsafe.

**Other variants around the niche.** Their fields lie wholly before or after
the niche bytes (1.4, step 6). A write through `&mut` to such a field is a
typed copy of the field's type, which may overwrite the field's own padding
with uninitialised bytes; it never reaches the niche bytes, since they lie
outside the field. This is why rustc never puts a niche inside the padding
of a field.

**`repr(C)` and `repr(u8)`.** `inhibit_enum_layout_opt` turns the niche
candidate off, so the layout is the tag then a union of the variant structs
(RFC 2195, "really tagged unions"). The tag still exports its niche (1.6).

**`UnsafeCell` and `MaybeUninit`.** `rustc_ty_utils/src/layout.rs`: "UnsafeCell
and UnsafePinned both disable niche optimizations". The layout of the cell's
content gets `largest_niche = None` and its scalars become `Scalar::Union`
(`layout_of_struct`, `NicheOptimizations::Disabled`). The reason: a shared
`&Option<UnsafeCell<X>>` lets one party read the discriminant while another
writes the content through the cell. With a `Mutex` or an atomic that is a
data race on the niche bytes, and under any aliasing model it is a write to
bytes that the shared reference treats as frozen. (The issue was, as I
recall, rust-lang/rust#68206; I did not check the number.) `MaybeUninit<T>`
is a union, so it has no niche: its bytes may be anything, including a niche
value.

### 1.9 Which Rust types have niches

From `compiler/rustc_ty_utils/src/layout.rs` and `library/core`:

| Type | Valid range | Niche |
|---|---|---|
| `bool` | `0..=1` | 254 values |
| `char` | `0..=0x10FFFF` | the rest of `u32` |
| `&T`, `&mut T`, `Box<T>`, `fn` pointers | start at 1 | 0 |
| `NonNull<T>` | `pattern_type!(*const T is !null)` today | 0 |
| `NonZero<uN>` | `pattern_type!(uN is 1..)` (`core/src/num/niche_types.rs`) | 0 |
| enum with a tag | the discriminants in use | the other tag values |
| `std::fs::File` on Unix | not `-1` (Rust 1.50) | `-1` |

Older releases wrote `NonNull` and `NonZero*` with
`#[rustc_layout_scalar_valid_range_start(1)]`. Master moved them to pattern
types, an internal feature. I did not check whether the attribute is gone.
Either way the range is attached to a *type*, by a perma-unstable attribute,
and constructing the type is `unsafe`.

Not niches: integers and floats (every bit pattern is valid), raw pointers,
padding bytes, anything under `UnsafeCell`, unions.

Alignment is not used: `&u64` has 7 more invalid low-bit patterns per
aligned word, but rustc only reserves 0.

## 2. Swift

Source: `docs/ABI/TypeLayout.rst`, "Fragile Enum Layout", and
`stdlib/public/SwiftShims/swift/shims/System.h`.

**Extra inhabitants.** Bit patterns of a type's size that are no value of
it. A C-like enum uses the smallest integer of bits (`i1`, `i3`); its unused
values are extra inhabitants. A native class reference has as extra
inhabitants the null pointer and addresses below
`SWIFT_ABI_*_LEAST_VALID_POINTER` (4096 by default, 4 GiB on 64-bit Darwin).

**Single-payload enum** (one case with data, others without). The data case
is the payload's own bits. The empty cases take the payload's extra
inhabitants in ascending order. Unused extra inhabitants pass on to the enum.
If there are too few, a tag bit (in practice a byte) is added after the
payload; the empty cases set it and number themselves in the payload area.
Example from the doc: `enum IntOrInfinity { NegInfinity, Int(Int),
PosInfinity }` is `<{ i64, i1 }>`: 9 bytes, stride 16. This is the same idea
as a Rust niche with one untagged variant.

**Multi-payload enum.** The tag goes into the *common spare bits*: bits that
every payload's valid values leave zero or ignore. The doc says only spare
bits of primitive integers are used (the high bits of an `i21`), plus pointer
spare bits. Payload bits are OR-ed with the tag bits, so the enum is one
integer. If the spare bits are too few, extra tag bits are added after the
payload; the empty cases share one tag value and number themselves in the
payload area. Example: `IntDoubleOrBignum` is `<{ i64, i2 }>`.

**Pointer spare bits on 64-bit.** `System.h`:
`SWIFT_ABI_DEFAULT_64BIT_SPARE_BITS_MASK = 0xFF00000000000007` (x86-64), and
`SWIFT_ABI_ARM64_SWIFT_SPARE_BITS_MASK = 0xF000000000000007` (Android arm64:
`0x00F0000000000007`, since top-byte tagging is in use there). The low three
bits come from 8-byte alignment of heap objects; the high bits from the
user address space. So `enum { A(Obj), B(Obj), C(Obj) }` of class
references is one word.

Why it is sound in Swift: an enum payload is not addressable in place. Swift
code changes a payload by matching it out and building a new case; the
compiler masks the tag bits off on extraction and ORs them back on
injection. No pointer to the payload ever sees the tag bits. This is the
point that matters for Luminus (4.6).

Whether an extra tag byte exports its unused values as extra inhabitants: I
believe it does not (`Int??` is 10 bytes, as I recall). Not checked.

## 3. Zig and OCaml

**Zig** (language reference, "Optional Pointers", "Tagged union", "enum").
`*T` may not be zero (unless `allowzero`), so `?*T` is one pointer with null
as `null`. Any other `?T` is `T` plus a flag byte: `?u64` is 16 bytes. A
`union(enum)` has a tag whose type is an enum of the smallest integer that
holds the field count (`u2` for three fields), stored in a byte. The layout
of a bare `union(enum)` is not specified; in practice it is the payload and
the tag, padded to the payload's alignment. As far as I know Zig does not
put tags in niches of the payload, nor `?Union` in the union's unused tag
values. Zig's error unions (`E!T`) are a different design: a global `u16`
error code, no payload in the error.

**OCaml** (manual, "Interfacing C with OCaml", value representation; Real
World OCaml, "Memory Representation of Values"). Every value is one word.
The low bit separates an immediate integer (bit 1) from a pointer to a heap
block (bit 0, since blocks are word aligned). A constant constructor is the
immediate integer of its index among the constant constructors. A
constructor with arguments is a block whose header tag byte is its index
among the non-constant ones (up to about 246). So `None` is the immediate 0
and `Some x` is a pointer to a block of one field. It is a niche argument
too, on the alignment of pointers, but it rests on boxing and a GC that
knows the encoding. Only one point bears on Luminus: OCaml separates by
*reading the value*, which needs every word to be defined at all times.

## 4. What is particular to Luminus

### 4.1 Who can read a tag today

From `lang.md` 2.6, 2.10, 3.5 and 4.6:

- **`match` on an address** reads the tag "through the access at `p`. It
  asks that access as a read does, at any part, with the content
  `.Init(v)`" (2.6). A `Shell` is no access. So a `match` needs an access to
  the *whole* cell, at some part.
- **The cut.** "A read or a write of `p.f` asks the access to the cell of
  `f`, and cuts the access to `p` to get it" (2.10). For a variant, the
  access is cut at the constructor its content states; "the shell keeps the
  tag" and the mend gives back "`.C` and no other constructor".
- **Parts.** A cut gives each field an access *at the same part*. A write
  asks part 1. So a field is written only when the whole was held at part 1
  before the cut, which means no one else holds any part of the cell. Below
  part 1 the mend "gives back the content of the shell and no other", and
  nothing is written.
- **The mend at part 1** "gives any content whose fields are what the cells
  hold" and finds or decides each erased field again (2.10). "The record may
  be invalid in between, and the error, if any, is where the whole is
  asked."
- **`Frozen`.** `freeze` consumes an access of some part and gives a fact
  forever (4.6). Part 1 is then never whole again, so no field is written.
- **Bytes.** `as_bytes` takes the *whole* access (at part 1; `as_full_bytes`
  below it), so a cut cell has no byte view until it is mended. A cut
  field's own cell has a byte view. Going back from bytes to a cell of `T`,
  `as_value`, owes `Valid(T, bytes)`, and `Valid` owes `whole(layout(T))`:
  "no field is erased or tracked ... at any depth" (3.5).
- **`copy_bytes`** is `memcpy` between two byte arrays; it needs those byte
  accesses, so the same rules apply.
- **Atomics.** `share` takes `Access(at, value)` at part 1 over a `Ref(u64)`
  (4.10). An atomic field of a variant is reached only through a cut at
  part 1.
- **Devices.** `device.read` asks `Plain(T)`, and `Plain` fails at a type
  with a tag and at a field that is erased (3.5).

So the rules already give what Rust gets from "writes through `&mut T` store
valid `T`", and more: *while any field of a cell is out at part 1, no one
can read the cell's tag, and the cell is checked whole before anyone can
again.* Rust cannot say this. A `&mut u64` may store any `u64`, and after
the borrow ends the enum is read with no check in between.

### 4.2 Can a layout use values that a proof rules out?

Take

```
R = (n: u64, ok: 0 Lt(nat(n), 10))
Option(R)
```

Proposal: lay `Option(R)` out as `R`, 8 bytes, with `.None` as `n = 10`.

Walk every way the tag could be read while `n` holds 10 with the content
saying `.Some`:

1. **A write of `p.value.n`.** `match p` in branch `.Some`, then
   `mut p.value.n = 10;` cuts `p` at `.Some`, then the record at `n`. The
   bytes now say `.None`. No access to `p` exists to `match` with, and none
   to `R`. To get one back the checker mends: the mend of `R` must find `ok:
   Lt(nat(10), 10)`, which fails; the program must write a valid `n` first.
   Then the mend of `Option(R)` gives `.Some`, whose bytes are right again.
   **Sound.**
2. **Fractional parts.** At part `q < 1` no field is written, and every
   holder sees bytes of the content of the shell. Many readers may load the
   tag at once. **Sound.**
3. **`match` on an address** needs the whole access (4.1). **Sound** while
   that rule holds.
4. **`memcpy`-style moves.** `copy_bytes` into `n`'s own cell is a write of
   `n` (case 1). `copy_bytes` of the whole cell needs `as_bytes` of the whole,
   so the cell is mended and valid; the copy carries valid bytes. **Sound.**
5. **Views as bytes.** At part 1, `as_bytes` of the whole, then writing 10
   into the bytes of `n`, then `as_value` back at `Option(R)`: `as_value`
   owes `Valid(Option(R), bytes)`, which owes `whole(layout(Option(R)))`,
   which is `.No` because `ok` is erased. So the cell cannot come back at
   `Option(R)`; it can only be freed, ended or written whole (4.6).
   **Sound**, and it rests on `whole`: a type that carries a proof niche is
   never whole, so no list of bytes is ever a value of it.
6. **`Valid` of bytes read from C.** The same: no `Valid` for a type that is
   not whole. Bytes from C never become an `Option(R)`. **Sound.**
7. **An `extern` that returns `Option(R)` or `R`.** The extern states the
   proof `ok`; it is trusted, as every extern is. If C returns `n = 10` it
   means `.None` here. This is the one trust boundary, `extern`, not a new
   hole, but the C side must know the encoding (4.4).
8. **Atomics.** `share` on `n` needs `n`'s access at part 1, so the outer cell
   is cut for as long as `n` is atomic. Other threads may store any `u64`; the
   tag is unreadable until `unshare` and the mend. This is exactly the case
   Rust hides niches under `UnsafeCell` for, and Luminus does not need to,
   because the discriminant read needs an access the shell does not give.
   **Sound** while `share` takes part 1.
9. **Volatile and devices.** `device.read` and `device.write` need `Plain`,
   which fails at an erased field and at a tag. **Sound.**
10. **LLVM.** LLVM sees plain loads and stores. The compiler must never put
    `!range` metadata or a `range` attribute *on a load of the field `n`*
    from the proof: `n` may hold 10 while cut, legitimately, and a later load
    of `p.value.n` in the same branch reads it. A range on the *tag* load of
    a `match` (valid `0..=10`) is fine, since that load needs the whole
    access. **Sound** if the backend keeps to this.
11. **An array.** A value `.Init(v)` may hold empty cells inside arrays: a
    `match` asks `.Init(v)`, not `Full` (2.6, 2.10). So a niche inside an
    array element could be undefined bytes when the tag is read. Rust
    propagates a niche through arrays (`layout_of_array_like`); Luminus must
    not. Every other scalar of a constructed value is full: a record content
    is a value, and only arrays hold `.Uninit` cells inside one.
12. **Async drivers.** A driver that `match`es a task's state or mail needs
    the access to that cell. A task that suspends with a field of its state
    cut does not hand up the whole access, so the driver cannot `match` it.
    Nothing new here: the same rule as case 3.

So yes: **a layout may soundly use values that a proof rules out, under the
rules of 2.6 and 2.10 as written.** The argument is not "every write stores
a valid value" (Rust's) but "no one reads the tag between a write and the
mend that re-checks the proof".

### 4.3 The condition on the layout primitive

`lang.md` 5: "An index is erased, so the layout is the same at every index",
and `cast` relies on `Family(from)` and `Family(to)` having one layout. The
empty and full cells of a some-type are taken at any value of the parameters
left out (2.10), with no code. So:

- **The excluded set must be closed in the declaration of the type, after
  monomorphization of `Type` binders and keys only.** `(n: u64, ok:
  Lt(nat(n), 10))` qualifies. `Below = type (k: Nat) { Below(n: u64, ok:
  Lt(nat(n), k)) }` does not, even at `Below(10)`: `Below(10)` and
  `Below(20)` must have one layout. A bound given by a key (2.15) does
  qualify, since keys are monomorphized like `Type` arguments.
- **The set must hold at every value of the other fields.** `ok: Lt(nat(n),
  nat(m))` with `m: u64` rules out `n = 2^64 - 1` whatever `m` is. That is a
  closed consequence, but deriving it is work; a first rule may ignore it.
- **The recognizer must be small and decided.** It reads the type of a field
  of class `0`, after evaluation with definitions folded, and accepts a few
  shapes: `Lt(nat(f), c)`, `Le(nat(f), c)`, `Lt(c, nat(f))`, `Eq(f, c)`, and
  the negations that are refutations, with `c` a closed numeral and `f` a
  field in the program of an integer type. Anything else gives no niche.
  Being conservative is always sound; claiming too much is unsound.
- **The niche must lie in a scalar outside every array**, and in a field of
  the record itself or of a record it holds inline (4.2, case 11).

What it costs the layout primitive (`layout` of `prelude.lus`, read by
`size_of`, `Rep`, `serialize`, `Reads`, `Pads`, `whole`, `Filled`,
`Bounded`, the `Valid` and `Plain` holes, the kernel and the backend):

- A scalar layout needs a valid range: `.Scalar(kind, size, align)` becomes
  `.Scalar(kind, size, align, low, high)` or gains a wrapper. Integers get
  the full range; `Ref(T)` gets `1 ..= 2^64 - size(T) - 1` where `size(T)` is
  closed (4.7); a tag gets its constructor numbers.
- A record's layout needs its niche, or `layout` computes it on demand: the
  offset, width and free range of the scalar chosen.
- A new constructor for the niche encoding, the analogue of
  `TagEncoding::Niche`: the untagged constructor, the range of constructor
  numbers encoded, `niche_start`, the niche's offset and width. `.OneWord`
  becomes one case of it: a `Ref` whose niche is 0.
- `serialize` writes `niche_start + (i - first)` at the niche for a tagged
  constructor; `Reads` decodes it; `Pads` must *not* count the niche bytes
  as free when a constructor other than the untagged one is current, since
  they are its tag.
- `laid_apart` and the law `layout_apart` (an `extern` today, "the one law of
  the reading") must be restated: the tag no longer lies before the fields;
  it lies inside the untagged constructor's record, and the other records lie
  before or after it. The law stays a fact of the layout that the backend
  checks (LUS9003), but its statement changes.
- `whole` is unchanged for proof niches (such a type is not whole). For a
  type niche (a tag inside a tag, a `Ref`), `Valid` must decode niche values
  from closed numbers, and refuse a niche value outside the encoded range.
- `Plain` fails at a niche-encoded tag as it fails at a tag today.
- The backend's own layout code (and its comparison, LUS9003) and the
  `match` lowering: the tag load is the niche scalar, then a compare, or the
  subtract-and-compare of 1.7, before the jump.
- Literal sizes in fixtures and benchmarks change.

### 4.4 C interop

`lang.md` 5 promises C that "a variant is a tag word followed by the largest
constructor, and a variant of the one-word shape above is one word". Niche
filling, narrower tags and per-constructor offsets all break that promise.
Two ways out, as Rust does it:

- a C-facing form, like `repr(C)`, that keeps the tag word and the shared
  offset, with the tag's free values still a niche for an enclosing type; or
- state the new layout as the C crossing and let C headers mirror it.

Rust takes the first. A type that crosses to C is rare and named at the
`extern`, so the first costs little here too. This needs a decision.

### 4.5 Risks, and where it is unsound

1. **A field write with no cut.** The argument needs every write of a field
   inside a variant to go through a cut at part 1. If a later feature lets a
   field of a variant be written while the whole is held below 1, or written
   through an address whose access did not come from the cut (a raw
   `with_address` view with its own access, an atomic view shared below
   part 1), proof niches become unsound. Today the bytes route is closed by
   `whole`, and every other route by part 1. Any new move of the checker
   that makes an access to a field must keep this.
2. **A `match` that reads the tag through a shell or a fact.** If `match`
   ever accepts a `Frozen`, a `Shell` or an invariant in place of an access,
   it must be one that excludes a cut field at part 1. `Frozen` does today.
3. **A proof that is false.** A value built in code under a false hypothesis
   (`n = 10` with `ok` from a contradiction) never runs. A false `extern`
   (one that gives `Lt(nat(n), 10)` of `n = 10`) does run: then `.Some`
   reads as `.None`. Today such an extern already makes an out-of-bounds
   index; this adds a misread tag. Same trust boundary, larger blast radius.
4. **The recognizer.** The layout is now a function of the *types of erased
   fields*. A recognizer that reads a parameter as closed, or that accepts a
   shape whose bound depends on another field, gives a niche that some value
   uses. This must be computed identically by `layout` (checker and kernel)
   and by the backend, and the kernel must check it from `lang.md`, not from
   the core's code.
5. **Arrays and `.Uninit`.** Case 11 of 4.2. Unsound if forgotten.
6. **LLVM metadata.** Case 10 of 4.2. Unsound if the backend emits a range on
   a field load from a proof bound.
7. **Held-whole values and padding.** A value held whole (> 4096 leaves) is
   moved by `memcpy`, padding included, and `copy_bytes` copies padding as
   it is. So no tag may live in the padding of a field: keep Rust's rule that
   other constructors lie wholly before or after the niche scalar.
8. **Speed.** A niche-encoded `match` is a compare (one niche variant) or a
   subtract, a compare and a select (several), where a tag word is a load and
   a jump table. Cheap, and the same code Rust emits.
9. **The `.Uninit` some-type move.** An empty cell of a some-type is taken
   at any parameters (2.10). Harmless only while the niche is the same at
   every parameter, which 4.3's first condition gives.

I found no case where the proof niche is unsound under `lang.md` as written,
given the conditions of 4.3. The weak points are future features that make a
second road to a field (risk 1) or to the tag (risk 2).

### 4.6 Why Swift's spare bits do not carry over

A tag scattered into spare bits shares bytes with a field. In Luminus,
`p.f.ref` is a `Ref` of the field's type, and a write of `p.f` is one store
of that type (2.10, 5). Storing a `u32` field clears the tag bits in its high
bits; the mend would have to store them again, and "finding, cutting,
mending ... leave nothing in the program" (5). Swift can do it because no
address of a payload exists. `rationale.md` already rejects "a tag packed
into the padding of a field, which no address of a field survives". Rust's
niche is the form that survives: the niche is the *whole* scalar of the
untagged constructor, which holds exactly its own value, and every other
constructor's fields lie apart from it.

What *does* carry over from Swift is the single-payload rule, which is
Rust's niche with one untagged constructor.

### 4.7 Type niches Luminus already has

Beyond proofs, Luminus has niches Rust has and some it does not:

- **Tags.** A tag holding `0 ..= k-1` has every other value free. This is
  what turns `Result(Unit, Stopped)` from 32 bytes into 16 (word tags) or 8
  (narrow tags), table below.
- **`Ref(T)`.** Its number is above zero and "the number plus `size(T)` is
  below `2^64`" (2.10). So `0` and `2^64 - size(T) .. 2^64 - 1` are invalid:
  `size(T) + 1` values, one wrapping range, exactly Rust's `WrappingRange`.
  Rust uses only 0. Only where `size(T)` is closed; `Ref(Array(T, nat(n)))`
  with `n` erased gets 0 alone. A `Ref` need not be aligned (`Aligned` is a
  separate fact), so no low-bit niche.
- **`Thread(R)`.** Not zero (5). Probably also 16-aligned from `malloc`, but
  that is not a rule today.
- **A code address.** Not stated to be non-zero in `lang.md`. Rust gives
  `fn` pointers the niche 0. Would need a rule.
- **`Dec(P)`.** Two constructors, a word tag today: `Option(Dec(P))` is 16
  bytes. With a one-byte tag and its niche, `Option(Dec(P))` is 1 byte.
- **Proof niches** (4.2): new, and only Luminus can do them.

Tag width. `rationale.md` gives the reasons for the tag word: a jump table
on the constructor's number, a payload aligned with no surprise padding, one
offset for every constructor so a field's address needs no second read.
Rust's rule keeps the first two: the smallest integer that holds the count,
widened to the alignment of the first fields, so the payload is aligned and
the tag fills what would be padding. Per-constructor offsets are still
constants known in the branch of the `match`; the "second read" does not
arise. The narrow tag changes `Valid`'s "`digits(choice(..), 8)` in its
first word" to the tag's width.

## 5. Comparison

Bytes of size (stride in parentheses where it differs). `T` is a sized type.
`Error` has 20 nullary constructors and `Other(number: i32)`; `Stopped =
Failed(error: Error) | Cancelled | TimedOut`. `B = (n: u64, ok: 0
Lt(nat(n), 10))`. `Three` has three constructors, each one `u32`.

| Approach | `Option(Ref(T))` | `Result(Unit, Stopped)` | `Option(u64)` | `Option(B)` | `Three` |
|---|---|---|---|---|---|
| Luminus today | 8 | 32 | 16 | 16 | 16 |
| Luminus, niches, word tag, shared offset | 8 | 16 | 16 | 16 | 16 |
| Luminus, niches, Rust's tag width | 8 | 8 | 16 | 16 | 8 |
| Luminus, that and proof niches | 8 | 8 | 16 | 8 | 8 |
| Rust | 8 | 8 | 16 | 16 (8 with an internal pattern type `u64 is 0..10`) | 8 |
| Swift | 8 | 7 (8), unsure | 9 (16) | 9 (16) | 5 (8) |
| Zig `?T` / `union(enum)` | 8 | 16 | 16 | 16 | 8 |
| OCaml | 8 + 16 on the heap for `Some` | 8 + a block per non-constant constructor | 8 + 16 heap (63-bit `int`) | n/a | 8 + 16 heap, and `int32` is boxed again |

How each row is reached:

- **Luminus, niches, word tag.** `Error` = 8 tag + `i32` at 8 → 16.
  `Stopped` puts `Cancelled` and `TimedOut` at tag values 21 and 22 of
  `Error` → 16. `Result` puts `.Ok` at 23 → 16.
- **Rust.** `Error`: tag `u8` widened to `u32` by the alignment of `i32`,
  field at 4 → 8, tag valid `0..=20`. `Stopped`: `Failed` untagged, the two
  others at 21 and 22; the tagged candidate would be 12 → 8. `Result`: `Ok`
  takes one value; `reserve(1)` on `0..=22` takes `0xFFFF_FFFF` (closer to
  zero read signed) → 8. `Three`: tag widened to `u32` → 8. `Option(u64)`:
  `u64` has no niche, tag `u8` widened to 8 bytes → 16.
- **Swift.** `Error` is single-payload over `Int32`, which has no extra
  inhabitants: 4 + a tag byte = 5. `Stopped` adds a byte: 6. `Result<Void,
  Stopped>` adds one more if the empty `Void` payload counts as a case with
  no payload, which I believe but did not check: 7. `Three` is multi-payload
  over `UInt32`, no spare bits: 4 + a tag byte = 5.
- **Zig.** `Error` = `i32` + tag byte → 8; `Stopped` → 12; `Result` → 16.
  Idiomatic Zig would use an error set instead, which is not the same type.
- **Proof niche.** `Option(B)` as `B` with `.None` as `n = 10` → 8.

## 6. Summary of what the design can rest on

- Rust's niche: one scalar's invalid values, `Niche { offset, value,
  valid_range }`; a struct exports its largest; `reserve` widens the range.
- Rust's choice: build the niche layout and the tagged one; the smaller
  wins, then the larger leftover niche, then tagged.
- Rust's niche layout: the largest constructor untagged; the others fit
  wholly before or after the niche scalar (since 1.65).
- Rust's tag: smallest integer, widened to the first fields' alignment; its
  unused values are a niche for an enclosing enum, even under `repr(C)`.
- Rust's decode: `relative = tag - niche_start`; in range → constructor
  `start + relative`, else the untagged one.
- Rust's soundness rests on typed writes storing valid values, and on
  `UnsafeCell` hiding niches where a write can race a discriminant read.
- Luminus's soundness for the same layouts rests on the cut instead: no
  `match` without the whole access, writes only at part 1, a mend that
  checks the record. That is strictly stronger, and it covers proof niches.
- Proof niches need: a bound closed in the declaration (not from an erased
  parameter), a small decided recognizer, no niche inside an array, no range
  metadata on field loads, and types with proof niches never `whole`.
- Swift's spare-bit tags do not survive field addresses; Rust's whole-scalar
  niche does.
- C crossing needs a fixed C-facing form or a restated promise.

Not checked here, and worth a look before the design is fixed: the exact
Swift sizes marked "unsure", the Rust issue number for `UnsafeCell`, whether
`rustc_layout_scalar_valid_range_*` still exists on master, and whether any
part of `lang.md` 4.8 (invariants) or 4.11 (drivers) gives an access to a
variant's field without a cut at part 1.
