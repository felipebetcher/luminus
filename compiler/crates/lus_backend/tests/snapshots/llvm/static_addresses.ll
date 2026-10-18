; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@d.0 = private global <{ i64 }> <{ i64 10 }>, align 8
@d.1 = private global <{ i32, [4 x i8], i64 }> <{ i32 5, [4 x i8] zeroinitializer, i64 6 }>, align 8
@d.2 = private constant <{ i64, i64, i64, i64 }> <{ i64 1, i64 2, i64 4, i64 8 }>, align 8
@d.3 = private constant <{ ptr, ptr, ptr, ptr, ptr }> <{ ptr @d.0, ptr getelementptr (i8, ptr @d.1, i64 8), ptr getelementptr (i8, ptr @d.2, i64 24), ptr @gate, ptr getelementptr (i8, ptr @block, i64 8) }>, align 8
@d.4 = private global <{ ptr }> <{ ptr getelementptr (i8, ptr @d.1, i64 8) }>, align 8

@gate = external global [8 x i8], align 8
@block = external global [16 x i8], align 8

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

; function follow
define internal fastcc void @f.follow(i64 noundef %v0) nounwind {
b0:
  %v2 = getelementptr [8 x i8], ptr @d.3, i64 %v0
  %v3 = load ptr, ptr %v2, align 8
  %v4 = load i64, ptr %v3, align 8
  call fastcc void @f.print_line(i64 noundef %v4)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  store i64 7, ptr @gate, align 8
  %v3 = getelementptr inbounds i8, ptr @block, i64 8
  store i64 9, ptr %v3, align 8
  call fastcc void @f.follow(i64 noundef 0)
  call fastcc void @f.follow(i64 noundef 1)
  call fastcc void @f.follow(i64 noundef 2)
  call fastcc void @f.follow(i64 noundef 3)
  call fastcc void @f.follow(i64 noundef 4)
  %v11 = load ptr, ptr @d.4, align 8
  store i64 11, ptr %v11, align 8
  %v14 = getelementptr inbounds i8, ptr @d.1, i64 8
  %v15 = load i64, ptr %v14, align 8
  call fastcc void @f.print_line(i64 noundef %v15)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
