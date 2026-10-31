; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [6 x i8] c"hello\00"

@d.0 = private constant <{ i64, i64 }> <{ i64 3, i64 4 }>, align 8
@d.1 = private constant <{ i64, i64, i64, i64, i64, i64 }> <{ i64 1, i64 2, i64 10, i64 20, i64 100, i64 200 }>, align 8
@d.2 = private constant <{ ptr, ptr, i64 }> <{ ptr @d.0, ptr @s.0, i64 7 }>, align 8
@d.3 = private constant <{ ptr }> <{ ptr @d.0 }>, align 8
@d.4 = private constant <{ ptr }> <{ ptr null }>, align 8
@d.5 = private constant <{ i8, [7 x i8], i64, i64, i8, [7 x i8], i64, [8 x i8] }> <{ i8 1, [7 x i8] zeroinitializer, i64 5, i64 6, i8 0, [7 x i8] zeroinitializer, i64 9, [8 x i8] zeroinitializer }>, align 8
@d.6 = private constant <{ i64, i64, i64, i64, i64, i8, [7 x i8], i64, i64, ptr }> <{ i64 1, i64 11, i64 12, i64 13, i64 14, i8 1, [7 x i8] zeroinitializer, i64 2, i64 3, ptr @f.double }>, align 8

declare i32 @putchar(i32 noundef)
declare i32 @puts(ptr noundef)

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

; function double
define internal fastcc noundef i64 @f.double(i64 noundef %v0) nounwind {
b0:
  %v1 = add i64 %v0, %v0
  ret i64 %v1
}

; function both
define internal fastcc noundef i64 @f.both(ptr noundef %v0) nounwind {
b0:
  %v1 = getelementptr inbounds i8, ptr %v0, i64 0
  %v2 = load i64, ptr %v1, align 8
  %v3 = getelementptr inbounds i8, ptr %v0, i64 8
  %v4 = load i64, ptr %v3, align 8
  %v5 = add i64 %v2, %v4
  ret i64 %v5
}

; function second_at
define internal fastcc noundef i64 @f.second_at(ptr noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = getelementptr inbounds [16 x i8], ptr %v0, i64 %v1
  %v3 = getelementptr inbounds i8, ptr %v2, i64 8
  %v4 = load i64, ptr %v3, align 8
  ret i64 %v4
}

; function first_or_zero
define internal fastcc noundef i64 @f.first_or_zero(ptr noundef %v0) nounwind {
b0:
  %v1 = load ptr, ptr %v0, align 8
  %t.0 = icmp eq ptr %v1, null
  br i1 %t.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
b1:
  %v2 = phi ptr [ %v1, %b0.arm0 ]
  %v3 = load i64, ptr %v2, align 8
  ret i64 %v3
b2:
  ret i64 0
}

; function measure
define internal fastcc noundef i64 @f.measure(ptr noundef %v0) nounwind {
b0:
  %t.0 = load i8, ptr %v0, align 1
  %t.1 = freeze i8 %t.0
  %v1.0 = zext i8 %t.1 to i64
  %t.2 = getelementptr i8, ptr %v0, i64 8
  %t.3 = load i64, ptr %t.2, align 8
  %v1.1 = freeze i64 %t.3
  %t.4 = getelementptr i8, ptr %v0, i64 16
  %t.5 = load i64, ptr %t.4, align 8
  %v1.2 = freeze i64 %t.5
  switch i64 %v1.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b0.arm1
  ]
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
b0.missing:
  unreachable
b1:
  %v2 = phi i64 [ %v1.1, %b0.arm0 ]
  ret i64 %v2
b2:
  %v3 = phi i64 [ %v1.1, %b0.arm1 ]
  %v4 = phi i64 [ %v1.2, %b0.arm1 ]
  %v5 = mul i64 %v3, %v4
  ret i64 %v5
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v1 = call fastcc noundef i64 @f.both(ptr noundef @d.0)
  call fastcc void @f.print_line(i64 noundef %v1)
  %v4 = call fastcc noundef i64 @f.second_at(ptr noundef @d.1, i64 noundef 2)
  call fastcc void @f.print_line(i64 noundef %v4)
  %v6 = getelementptr inbounds i8, ptr @d.2, i64 0
  %v7 = load ptr, ptr %v6, align 8
  %v8 = getelementptr inbounds i8, ptr %v7, i64 8
  %v9 = load i64, ptr %v8, align 8
  call fastcc void @f.print_line(i64 noundef %v9)
  %v10 = getelementptr inbounds i8, ptr @d.2, i64 8
  %v11 = load ptr, ptr %v10, align 8
  %t.0 = call i32 @puts(ptr noundef %v11)
  %t.1 = freeze i32 %t.0
  %v12 = sext i32 %t.1 to i64
  %v14 = call fastcc noundef i64 @f.first_or_zero(ptr noundef @d.3)
  call fastcc void @f.print_line(i64 noundef %v14)
  %v16 = call fastcc noundef i64 @f.first_or_zero(ptr noundef @d.4)
  call fastcc void @f.print_line(i64 noundef %v16)
  %v18 = call fastcc noundef i64 @f.measure(ptr noundef @d.5)
  call fastcc void @f.print_line(i64 noundef %v18)
  %v20 = getelementptr inbounds [24 x i8], ptr @d.5, i64 1
  %v21 = call fastcc noundef i64 @f.measure(ptr noundef %v20)
  call fastcc void @f.print_line(i64 noundef %v21)
  %v23 = getelementptr inbounds i8, ptr @d.6, i64 64
  %v24 = load ptr, ptr %v23, align 8
  %v26 = call fastcc noundef i64 %v24(i64 noundef 21)
  call fastcc void @f.print_line(i64 noundef %v26)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
