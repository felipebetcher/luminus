; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)

; function twice
define internal fastcc noundef i64 @f.twice(i64 noundef %v0) nounwind {
b0:
  %v2 = mul nuw i64 %v0, 2
  ret i64 %v2
}

; function apply
define internal fastcc noundef i64 @f.apply(ptr noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = call fastcc noundef i64 %v0(i64 noundef %v1)
  ret i64 %v2
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v2 = call fastcc noundef i64 @f.apply(ptr noundef @f.twice, i64 noundef 25)
  %t.0 = trunc i64 %v2 to i32
  %t.1 = call i32 @putchar(i32 noundef %t.0)
  %t.2 = freeze i32 %t.1
  %v3 = sext i32 %t.2 to i64
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
