; the LLVM IR of a Luminus program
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

; function bump
define internal fastcc void @f.bump(ptr noundef %v0) nounwind {
b0:
  %v1 = load i64, ptr %v0, align 8
  %v3 = add nuw i64 %v1, 1
  store i64 %v3, ptr %v0, align 8
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v0 = alloca [8 x i8], align 8
  %v7 = alloca [8 x i8], align 8
  %v15 = alloca [32 x i8], align 8
  store i64 0, ptr %v0, align 8
  br label %b1
b1:
  %v2 = phi i64 [ 0, %b0 ], [ %v11, %b3 ], [ %v13, %b4 ]
  %v3 = phi i64 [ 0, %b0 ], [ %v10, %b3 ], [ %v3, %b4 ]
  %v4 = phi ptr [ %v0, %b0 ], [ %v7, %b3 ], [ %v7, %b4 ]
  %v6 = icmp uge i64 %v2, 5
  br i1 %v6, label %b5, label %b2
b2:
  call fastcc void @f.bump(ptr noundef %v0)
  %v8 = icmp ne ptr %v7, %v4
  br i1 %v8, label %b4, label %b3
b3:
  %v10 = add nuw i64 %v3, 1
  %v11 = add nuw i64 %v2, 1
  br label %b1
b4:
  %v13 = add nuw i64 %v2, 1
  br label %b1
b5:
  %v14 = load i64, ptr %v0, align 8
  call fastcc void @f.print_line(i64 noundef %v14)
  call fastcc void @f.print_line(i64 noundef %v3)
  %v16 = getelementptr inbounds i8, ptr %v15, i64 8
  %v19 = getelementptr inbounds [8 x i8], ptr %v16, i64 0
  store i64 10, ptr %v19, align 8
  %v22 = getelementptr inbounds [8 x i8], ptr %v16, i64 1
  store i64 20, ptr %v22, align 8
  %v25 = getelementptr inbounds [8 x i8], ptr %v16, i64 2
  store i64 30, ptr %v25, align 8
  %v26 = load i64, ptr %v19, align 8
  %v27 = load i64, ptr %v22, align 8
  %v28 = load i64, ptr %v25, align 8
  %v29 = add nuw i64 %v26, %v27
  %v30 = add nuw i64 %v29, %v28
  call fastcc void @f.print_line(i64 noundef %v30)
  call fastcc void @f.print_line(i64 noundef 48)
  call fastcc void @f.print_line(i64 noundef 32)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
