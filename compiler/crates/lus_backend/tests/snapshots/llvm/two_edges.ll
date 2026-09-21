; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)

; function pick
define internal fastcc noundef i64 @f.pick(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = icmp uge i64 %v0, %v1
  br i1 %v2, label %b2, label %b1
b1:
  br label %b3
b2:
  br label %b3
b3:
  %v3 = phi i64 [ %v0, %b1 ], [ %v1, %b2 ]
  %v4 = icmp uge i64 %v3, %v3
  br i1 %v4, label %b4, label %b4
b4:
  ret i64 %v3
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v2 = call fastcc noundef i64 @f.pick(i64 noundef 51, i64 noundef 52)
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
