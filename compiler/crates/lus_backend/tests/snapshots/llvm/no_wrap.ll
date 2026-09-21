; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)

; function mix
define internal fastcc noundef i64 @f.mix(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = add nuw i64 %v0, %v1
  %v3 = sub nuw i64 %v2, %v1
  %v4 = mul nuw i64 %v3, %v0
  %v5 = lshr i64 %v4, 1
  %v6 = add i64 %v5, %v1
  ret i64 %v6
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v2 = call fastcc noundef i64 @f.mix(i64 noundef 3, i64 noundef 4)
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
