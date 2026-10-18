; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@d.0 = private global <{ i64 }> <{ i64 0 }>, align 8
@d.1 = private global <{ i64 }> <{ i64 0 }>, align 8

declare void @exit(i32 noundef)

; function bump
define internal fastcc void @f.bump() nounwind {
b0:
  %v1 = load i64, ptr @d.0, align 8
  %v3 = add nuw i64 %v1, 1
  store i64 %v3, ptr @d.0, align 8
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call fastcc void @f.bump()
  call fastcc void @f.bump()
  call fastcc void @f.bump()
  %v1 = load i64, ptr @d.0, align 8
  %v3 = load i64, ptr @d.1, align 8
  %v4 = add nuw i64 %v1, %v3
  %t.0 = trunc i64 %v4 to i32
  call void @exit(i32 noundef %t.0)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
