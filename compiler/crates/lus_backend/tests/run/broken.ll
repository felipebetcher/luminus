; broken.ll
; Written by hand, and on purpose not LLVM IR: `%nope` is never defined. The
; harness is shown to carry what `clang` said back to the person reading the
; test, instead of a bare "the build failed".

define i32 @main() {
b0:
  ret i32 %nope
}
