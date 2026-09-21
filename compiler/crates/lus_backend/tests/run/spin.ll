; spin.ll
; Written by hand: a program that never ends, so the time limit of the harness
; can be shown to work.
;
; The loop reads and writes a global as `volatile`, which is a side effect.
; Without one, LLVM is free to delete a loop that does nothing, and at `-O2`
; the program would end after all.

@spin.tick = global i64 0

define i32 @main() {
b0:
  br label %b1
b1:
  %v0 = load volatile i64, ptr @spin.tick
  %v1 = add i64 %v0, 1
  store volatile i64 %v1, ptr @spin.tick
  br label %b1
}
