# Luminus against C

Each program of this directory is a `.lus` and a `.c` that do the same work.
Each was built three ways, with the commands of `run.sh`:

- **Luminus**: `lus build`, with the facts its proofs give LLVM;
- **No facts**: `lus build --no-attributes`, the same program without them;
- **C**: `clang -O2`.

The three builds of a program print the same lines and end with the same
status. Instructions were counted in one run; time is the median user time of
five.

Measured on 29/11/2026 at `c39a57aaf`, release build, on a 4-core x86_64
Linux machine with clang 21.1.8 and rustc 1.96.0. That machine has no
hardware counters, so instructions come from valgrind
(`cachegrind --cache-sim=no`) and time from GNU time.

## Results

| Program | Luminus (ms) | No facts (ms) | C (ms) | Luminus (M instr.) | C (M instr.) | Luminus / C |
|---|--:|--:|--:|--:|--:|--:|
| buckets | 50 | **410** | 50 | 590 | 590 | 1.00 |
| chain | 270 | 280 | 280 | 3,199 | 3,199 | 1.00 |
| copy | 450 | 450 | 450 | 11,387 | 11,387 | 1.00 |
| crc | 400 | 390 | 390 | 1,028 | 1,028 | 1.00 |
| fannkuch | 210 | 200 | 200 | 980 | 962 | 1.02 |
| first | 80 | 80 | 80 | 1,131 | 1,131 | 1.00 |
| jump | 90 | 90 | 90 | 493 | 493 | 1.00 |
| kinds | 40 | 40 | 40 | 426 | 918 | **0.46** |
| matmul | 580 | 580 | 580 | 9,300 | 9,300 | 1.00 |
| prefix | 250 | 250 | 240 | 2,950 | 2,950 | 1.00 |
| scan | 430 | 430 | 430 | 4,593 | 4,593 | 1.00 |
| scatter | 90 | 90 | 90 | 492 | 492 | 1.00 |
| search | 1,150 | 1,140 | 1,070 | 1,675 | 1,675 | 1.00 |
| sieve | 700 | 660 | 700 | 4,562 | 5,090 | **0.90** |
| sort | 880 | 850 | 840 | 2,644 | 2,661 | 0.99 |
| trees | 200 | 190 | 190 | 2,582 | 2,530 | 1.02 |
| windows | 70 | 70 | 70 | 582 | 721 | **0.81** |

- Geometric mean of Luminus / C in instructions: **0.94**, 6% fewer.
- The same as C in 11 programs, fewer instructions in 4, at most 2% more in
  2 (`fannkuch` and `trees`).

## Where the facts come from

Proofs are erased before code is generated, but what they prove reaches LLVM
as facts: `nonnull`, `noalias`, `nuw`, ranges, branches that cannot be taken.
C has no way to say these in a type. The head of each file says what its
types say:

- **kinds (0.46×).** A class read from memory is one of four values, so the
  `match` on it has no other branch (lang.md 2.6). C's `switch` on an enum
  must let any other number through, since an enum's object holds any value
  of its type. C gets there only with a `__builtin_unreachable()` written by
  hand.
- **windows (0.81×).** The type proves that an offset and an index add up to
  less than the count, so the 32-bit sum does not wrap and is emitted as
  `add nuw` (lang.md 2.12). In C a sum of two `uint32_t` may wrap, so LLVM
  vectorizes the loop behind a test.
- **sieve (0.90×).** Each index is inside the block, and `j + i` does not
  wrap.
- **buckets.** A width read from the table is a power of two, proved in its
  type, so the remainder is a mask. With the facts, 50 ms, the same as C,
  which writes the mask by hand. Without them, 410 ms: **8.2× slower**. It is
  the direct measure of what the proofs are worth in machine code.

## Reproducing

```
bench/run.sh save   # measures every program and keeps it as the baseline
bench/run.sh        # measures again and compares with the baseline
```

`run.sh` checks that the three builds agree before it times anything.
