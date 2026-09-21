; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

; function nothing
define internal fastcc void @f.nothing() nounwind {
b0:
  ret void
}

; function three
define internal fastcc noundef { i64, ptr, ptr } @f.three() nounwind {
b0:
  %t.0 = insertvalue { i64, ptr, ptr } poison, i64 18446744073709551615, 0
  %t.1 = insertvalue { i64, ptr, ptr } %t.0, ptr null, 1
  %t.2 = insertvalue { i64, ptr, ptr } %t.1, ptr @f.nothing, 2
  ret { i64, ptr, ptr } %t.2
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call fastcc void @f.nothing()
  %t.0 = call fastcc noundef { i64, ptr, ptr } @f.three()
  %v0 = extractvalue { i64, ptr, ptr } %t.0, 0
  %v1 = extractvalue { i64, ptr, ptr } %t.0, 1
  %v2 = extractvalue { i64, ptr, ptr } %t.0, 2
  call fastcc void %v2()
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
