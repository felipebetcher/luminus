# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`

- **2.2, "The top level".** One sentence allows a definition of a value of
  class `1` or `*` as a value form or with `const`; the next says a
  definition of class `1` or `tracked` at the top level is LUS2031. 2.15
  allows a constant of class `1` with no token inside. The two disagree on
  class `1`. Found by the writer of 2.10 to 3.
- **2.3, the examples `Vec(items, mine)` and `Vec(items, id = r, A =
  mine)`.** They take `Vec` to have `id: Region` with no default, while the
  some-type `Vec(T = u64)` needs every parameter left out to be erased or
  to have a default. It holds if `id` is found from the default of `A`; the
  text does not say so. Found by the writer of 2.10 to 3.
- **2.10, "Bytes".** It gives the bytes of a cell as "cells of `u8`", which
  cannot hold a piece of an address, and leaves the formers to `bytes.lus`.
  It is written again from D51 to D53 once the owner settles what a cell of
  bytes is. 3.5 and section 6 follow. Found by the writer of 2.10 to 3.
- **2.10 and 4.2, `Alloc`.** D22 gives it a part. 2.10 states the cut below
  1 as D20 has it; it has to name `Device` with the three others.
