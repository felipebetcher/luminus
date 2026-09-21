; with_c.ll
; Written by hand: it calls a function of `with_c.c`, which the harness puts on
; the same `clang` command line. This is the path a `NAME.c` next to a
; `NAME.rir` takes.

declare i64 @lus_add_and_show(i64, i64)

define i32 @main() {
b0:
  %v0 = call i64 @lus_add_and_show(i64 20, i64 22)
  %v1 = trunc i64 %v0 to i32
  ret i32 %v1
}
