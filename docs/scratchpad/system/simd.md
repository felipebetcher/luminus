# SIMD: what is built, and what waits on a decision

Branch `feat/simd`, off `externs`. Decided 6 of `README.md`: a vector of
`n` lanes over an integer type, each operation an `extern` whose statement
is the scalar statement lane by lane.

## No new syntax was needed for the type

`Vector(sign, width, lanes)` is an `extern` type former, the same form as
`Integer(sign, width)` and `Float(precision)`:

```
pub Lanes = 0 type { pub X2, pub X4, pub X8, pub X16, pub X32, pub X64 };
pub extern Vector: function (sign: Sign, width: Width, lanes: Lanes) -> * Type;
pub u32x4 = Vector(.Unsigned, .W32, .X4);
```

Every operation is an `extern` with keys, as in `machine.lus`, and each
statement is a function type `function (i: Nat, below: Lt(i, count(lanes)))
-> P(i)`, which `Misses` and `Divides` of `machine.lus` already use. So
nothing in this piece touches the grammar. What waits is below. Each item
is a choice of surface or of rule, and none of it is built.

## For the user's decision

### 1. A vector literal (syntax): decided a, built

`lang.md` 2.10 and 2.15, `rationale.md` the same. The literal is the
`splat` and `insert` calls, and `lane` computes on them. A literal whose
items are all closed is a value form, the chain read as written, as the
float literal is: a top-level definition, a `const`, a key and `.ref` of a
vector type work, and the backend emits one constant vector (branch
`feat/simd-const`). What was weighed:

There is no way to write a constant vector. A program writes `splat` then
an `insert` per lane, and the checker sees no value form, so nothing on a
vector reduces on literals.

What real languages do:

| Language | Constant vector |
|---|---|
| Zig | `const v: @Vector(4, u32) = .{ 1, 2, 3, 4 };`, an array literal coerced by the expected type |
| Odin | `v: #simd[4]u32 = {1, 2, 3, 4}`, a compound literal by the expected type |
| GCC, Clang | `(v4si){ 1, 2, 3, 4 }`, a compound literal |
| Rust | `u32x4::from_array([1, 2, 3, 4])`, a `const fn` over an array, no syntax |
| Swift, C#, Mojo | `SIMD4<UInt32>(1, 2, 3, 4)`, `Vector128.Create(...)`, `SIMD[DType.uint32, 4](...)`: a constructor call |

Options:

- **a.** `[1, 2, 3, 4]` where a `Vector` is expected. `lang.md` 2.10 already
  types `[a, b]` by the expected type, as a `List` or an `Array`, so this is
  one more expected type for an existing form, not a new token. The literal
  would be a value form, of `count(lanes)` items. On it `lane(v, i)`
  computes, and the operations could reduce on literals, as those of
  `machine.lus` and `floats.lus` do.
- **b.** An extern `from_array(items: Array(Integer(sign, width),
  count(lanes)))`, as Rust does. No new syntax, but it is no single
  instruction, since an array value is an aggregate in LLVM and a vector is
  not. It is a value form only if a rule says so.
- **c.** A compound literal of its own, as GCC does. That is a second form
  for what `[...]` already is.

**Recommendation: a.** It adds no form, only an expected type. It makes
constants constants of LLVM, and it gives the checker a value form to
compute on. It changes `lang.md` 2.10 and 2.15 (value forms), so it is yours
to decide.

### 2. Operators on vectors (rule of 2.12)

Today a program calls `add_wrap(a, b)` by name. No operator takes a vector.

| Language | `a + b` on vectors |
|---|---|
| Rust `std::simd` | wraps, never panics |
| GCC, Clang | wraps |
| Swift | `&+` wraps; `+` traps on overflow |
| Zig | `+` is checked in safe builds, `+%` wraps |

Options:

- **a.** None: every vector operation is called by name, as now.
- **b.** The operators of 2.12 on vectors, meaning the wrapping forms.
- **c.** The operators of 2.12 on vectors with their meaning of 2.12, the
  exact forms, each owing a fact of every lane.

**Recommendation: a, for now.** b gives `+` two meanings, exact on integers
and wrapping on vectors. In a language where `+` is the form that owes a
fit, that difference is a trap. c is the consistent end state. But what a
lane-wise `+` owes is `function (i, below) -> Fits(...)`, and a hole of 3.1
does not decide a statement over every `i`. So c waits for a way to decide
such holes, or for the program to write the lambda.

### 3. A shuffle with constant indices — built

Built on `feat/simd-ops` as recommended: `shuffle(a, b, indices)`, the
indices a key `const Array(u32, count(out))` into `a` and `b` joined, `out`
a key that defaults to the count of the operands, `inside` a computation
`indices_below` on the closed key, and lane `i` stated as
`shuffled(a, b, content_at(indices, i))`. One `shufflevector`. No grammar.
The checker and the kernel had to learn to read a key array inside a type:
see "Found while building" below.

### 4. Reading a vector out of an array — built

Built as **a**, with the plain names unaligned: `load_lanes`,
`store_lanes`, `load_lanes_aligned`, `store_lanes_aligned`. A load owes
`Filled` of the cells it reads, the goal form 3.1 decides; a store gives
the new content written out, `append(take(i, cells), append(written,
drop(i + c, cells)))`, with `written` erased and its facts. A first try
that gave the stored content as an unknown list with `take`/`drop`
equations could not check a load of a window the store overlaps.

Left for the user: nothing states that the heap gives 16 bytes. The
aligned forms owe `Aligned(Vector(...), at)` of the array, and today a
program proves it by testing `address(at) % 16`, as `examples/lanes.lus`
does. A fact on `Alloc(at, heap)` (or a field of `alloc_array`) would need
the model's allocator to allocate at 16 (`alloc_cells (ty_align T)` in
`heap.v` today), and the same of `resize_array`.

### 5. Surface choices made here, for review

- `Lanes` is a closed type with constructors `X2` to `X64`, so a type reads
  `Vector(.Unsigned, .W32, .X4)`. A `Nat` count, `Vector(.Unsigned, .W32,
  4)`, reads better but admits counts with padding (rationale 2.10). The
  names `X2` to `X64` are mine.
- A mask is a vector of the operands' type, lanes all ones or zero, as GCC's
  vector extensions and Rust's `Mask<T, N>` lay it out. LLVM's `<n x i1>` is
  not used (rationale 2.10). The cost: a comparison is `icmp` then `sext`,
  and `select` is `icmp slt 0` then `select`, two LLVM instructions each,
  which each target makes one compare or one blend.
- A vector is aligned to the lesser of its size and 16 bytes, not to its
  size as in Rust. `alloc` is `malloc`, which gives 16 on both targets, and
  `placed` would otherwise state an alignment the heap does not give. That
  is a hole in soundness, so it was closed here. The other way is an
  allocator that honours the alignment: `posix_memalign` in `alloc`, and a
  copy in `resize_array`, since `realloc` keeps 16 only. Yours to choose, if
  32-byte alignment for AVX is wanted.
- `select` reads the top bit of each mask lane (`icmp slt 0` then
  `select`). A bitwise select, `(m & a) | (~m & b)`, would be one `bsl` on
  arm64 instead of `cmlt` plus `bsl`, and gives the same result on every
  mask a comparison makes. It was not taken, since a program writes it
  already with `and`, `not` and `or`, and LLVM makes `bsl` of that.
- The names of the operations are those of `machine.lus` (`add_wrap`,
  `min`, `lt`), reached through `std.simd`. A file that imports both writes
  `std.simd.add_wrap`, or binds the vector ones to names of its own.

## Found while building

1. The kernel forces an argument of `add` twice where it is not closed:
   once in `closed_number` and once more in the `match` of the body. A
   recursion of the form `add(self(k), x)` on stuck lanes therefore costs
   2^k: the bytes of a `u8x16` were LUS9002. `vector_bits` and `sum_lanes`
   now put the new lane first (`add(x, self(k))`), which costs one step per
   lane. The cause in the kernel stays: `literal_rule` could reuse the
   forced arguments. Any function of the library that recurses in the
   first operand of `add` meets the same cost.
2. Found by the backend: a float inside a variant in memory was loaded and
   stored as `i64`, and LLVM refused the module. Fixed in
   `lus_backend/src/llvm/memory.rs`, with a test.
3. The interpreter placed every slot at 16. It now places each at the
   alignment of its layout, which strict mode needed for vectors.
4. In the checker, a decided hole `_` gives the bound `Lt(3, count(.X4))`
   of a lane, and `.Refl` does not: LUS2024.
5. A key array read inside a type was refused three ways: the kernel saw
   the value form `[a, b]`, a `List(T)`, where the type reads the contents
   of an array (LUS7001); a `const` local array given to a key was stuck
   at `contents` (LUS2029); and the call of `shuffle` was LUS9003. Fixed in
   `lus_elab` (a key is carried as the array's values, and a type reads it
   as the list of its full cells), `lus_core::quote` (a list of values
   built to its end is the literal it is written as) and the strict
   machine of `lus_kernel` (a constant array is read as its values where
   code runs). The backend erases a key at the call of an extern.
6. Open, not specific to vectors: an access whose content is a list
   written out around an erased array, read inside a `match` that is not in
   tail position, is accepted by the checker and refused by the kernel
   (LUS7001). Where the paths meet, the checker writes the content one step
   further, `Cons(.Init(1), append(take(5, contents([2, ..])), written))`,
   without the proof of its length that `rationale.md` 2.10 asks of every
   list it writes for an array, and the kernel cannot read the length of
   `written`. In tail position, or with no read in the branch, it passes.
   `examples/lanes.lus` keeps its reads out of that shape. Reproduction:

   ```
   (Ref, Access) = std.memory;
   extern put: function (at: Ref(Array(u32, 8)), cells: 0 Array(u32, 8), access: Access(at, cells))
       -> (written: 0 Array(u32, 2), filled: Filled(written),
           access: Access(at, append(take(6, cells), written)));
   both = function (x: u32) -> u32 {
       numbers: Array(u32, 8) = [1, 2, 3, 4, 5, 6, 7, 8];
       put(at = numbers.ref);
       more: u32 = match x == 0 {
           .Yes(proof = zero) { numbers[0] }
           .No { 0 }
       };
       x
   };
   ```

   Wrapping the content in `Sized` where `meets.rs` takes a branch's token
   (`end_of_probed_path`, `held_at_this_end`) was tried and did not reach
   the type the tuple is written with.

5. The strict evaluator's `whnf` (`lus_core/src/strict.rs`, `Run::whnf`,
   the arm on `Value::Rigid(Head::Global(_), _)` before the stuck call is
   eliminated again) re-ran a stuck call each time a value was forced, so
   a vector literal counted its calls five times over against the kernel
   and `lang.md` 2.15. That arm now returns a vector literal as it stands.
   The float literal `from_bits(p, n)` takes the same path and may count
   the same way: the fix is one more `|| crate::float::literal_call(...)`
   in that guard, checked against the kernel on a branch with floats.

## Not done, by decision

Gather, scatter, division of lanes, shuffle by a runtime index; vectors of
floats; vectors across the C ABI; more than one feature set per build.
