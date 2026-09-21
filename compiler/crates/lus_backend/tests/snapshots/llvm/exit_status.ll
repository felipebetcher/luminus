; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare void @exit(i32 noundef)

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = trunc i64 7 to i32
  call void @exit(i32 noundef %t.0)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
