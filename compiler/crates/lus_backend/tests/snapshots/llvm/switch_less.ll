; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"less\00"
@s.1 = private constant [9 x i8] c"not less\00"

declare i32 @puts(ptr noundef)

; function show_less
define internal fastcc void @f.show_less(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = icmp uge i64 %v0, %v1
  br i1 %v2, label %b2, label %b1
b1:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
b2:
  %t.2 = call i32 @puts(ptr noundef @s.1)
  %t.3 = freeze i32 %t.2
  %v6 = sext i32 %t.3 to i64
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call fastcc void @f.show_less(i64 noundef 3, i64 noundef 5)
  call fastcc void @f.show_less(i64 noundef 5, i64 noundef 3)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
