; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)

declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)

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

; function start
define internal fastcc void @f.start() nounwind {
b0:
  br label %b1
b1:
  %v1 = phi i64 [ 0, %b0 ], [ %v19, %b6 ]
  %v2 = phi i64 [ 0, %b0 ], [ %v16, %b6 ]
  %v4 = icmp uge i64 %v1, 20000
  br i1 %v4, label %b7, label %b2
b2:
  %stack.b2 = call ptr @llvm.stacksave.p0()
  %v6 = alloca [8 x i8], i64 100, align 8
  br label %b3
b3:
  %v8 = phi i64 [ 0, %b2 ], [ %v12, %b4 ]
  %v9 = icmp uge i64 %v8, 100
  br i1 %v9, label %b5, label %b4
b4:
  %v10 = getelementptr inbounds [8 x i8], ptr %v6, i64 %v8
  store i64 %v8, ptr %v10, align 8
  %v12 = add nuw i64 %v8, 1
  br label %b3
b5:
  %v14 = getelementptr inbounds [8 x i8], ptr %v6, i64 99
  %v15 = load i64, ptr %v14, align 8
  %v16 = add nuw i64 %v2, %v15
  %v17 = icmp ne i64 %v15, 99
  br i1 %v17, label %b5.arm1, label %b6
b5.arm1:
  call void @llvm.stackrestore.p0(ptr %stack.b2)
  br label %b7
b6:
  %v19 = add nuw i64 %v1, 1
  call void @llvm.stackrestore.p0(ptr %stack.b2)
  br label %b1
b7:
  call fastcc void @f.print_line(i64 noundef %v2)
  call fastcc void @f.print_line(i64 noundef 0)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
