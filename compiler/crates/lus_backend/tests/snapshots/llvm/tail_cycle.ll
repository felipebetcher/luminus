; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)

; function print_u64
define internal fastcc void @f.print_u64(i64 noundef %v0) nounwind {
b0:
  br label %b1
b1:
  %v2 = phi i64 [ %v0, %b0 ], [ %v8, %b3 ]
  %v3 = phi i64 [ 0, %b0 ], [ %v10, %b3 ]
  %v5 = icmp uge i64 %v2, 10
  br i1 %v5, label %b3, label %b2
b2:
  %v7 = icmp ne i64 %v3, 0
  br i1 %v7, label %b5, label %b4
b3:
  %v8 = sub nuw i64 %v2, 10
  %v10 = add nuw i64 %v3, 1
  br label %b1
b4:
  %v12 = add nuw i64 %v2, 48
  %t.0 = trunc i64 %v12 to i32
  %t.1 = call i32 @putchar(i32 noundef %t.0)
  %t.2 = freeze i32 %t.1
  %v13 = sext i32 %t.2 to i64
  ret void
b5:
  call fastcc void @f.print_u64(i64 noundef %v3)
  br label %b4
}

; function print_line
define internal fastcc void @f.print_line(i64 noundef %v0) nounwind {
b0:
  call fastcc void @f.print_u64(i64 noundef %v0)
  %t.0 = trunc i64 10 to i32
  %t.1 = call i32 @putchar(i32 noundef %t.0)
  %t.2 = freeze i32 %t.1
  %v2 = sext i32 %t.2 to i64
  ret void
}

; function is_even
define internal tailcc noundef i64 @f.is_even(i64 noundef %v0) nounwind {
b0:
  %v2 = icmp ne i64 %v0, 0
  br i1 %v2, label %b2, label %b1
b1:
  ret i64 1
b2:
  %v5 = sub nuw i64 %v0, 1
  %t.0 = musttail call tailcc noundef i64 @f.is_odd(i64 noundef %v5)
  ret i64 %t.0
}

; function is_odd
define internal tailcc noundef i64 @f.is_odd(i64 noundef %v0) nounwind {
b0:
  %v2 = icmp ne i64 %v0, 0
  br i1 %v2, label %b2, label %b1
b1:
  ret i64 0
b2:
  %v5 = sub nuw i64 %v0, 1
  %t.0 = musttail call tailcc noundef i64 @f.is_even(i64 noundef %v5)
  ret i64 %t.0
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v1 = call tailcc noundef i64 @f.is_even(i64 noundef 1000000)
  call fastcc void @f.print_line(i64 noundef %v1)
  %v3 = call tailcc noundef i64 @f.is_even(i64 noundef 1000001)
  call fastcc void @f.print_line(i64 noundef %v3)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
