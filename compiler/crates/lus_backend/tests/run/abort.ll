; abort.ll
; Written by hand: it raises a signal instead of ending. A program a signal
; killed has no exit status, and the harness has to say so rather than invent
; one.

declare void @abort()

define i32 @main() {
b0:
  call void @abort()
  unreachable
}
