; exit3.ll
; Written by hand, like the rest of this folder. It ends the program with a
; status of its own, so the harness is shown to read a status above 0.

declare void @exit(i32)

define i32 @main() {
b0:
  call void @exit(i32 3)
  unreachable
}
