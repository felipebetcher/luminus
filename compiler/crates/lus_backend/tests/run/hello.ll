; hello.ll
; The emitter is a stub, so the harness is proved on LLVM IR written by hand.
; This one prints one line through `puts` and ends at 0.
;
; There is no `target triple` line: the module then takes the one of the
; machine it is built on, so this file builds on either first target.

@s.hello = private unnamed_addr constant [12 x i8] c"hello world\00"

declare i32 @puts(ptr)

define i32 @main() {
b0:
  %v0 = call i32 @puts(ptr @s.hello)
  ret i32 0
}
