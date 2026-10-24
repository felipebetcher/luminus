; the LLVM IR of a Luminus program
target triple = "x86_64-unknown-linux-gnu"

declare i64 @big_last(ptr noundef byval([5001 x i64]) align 8)
declare void @big_of(ptr sret([5001 x i64]) align 8, i64 noundef)
declare i32 @putchar(i32 noundef)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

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
  %t.0 = alloca [5001 x i64], align 8
  %t.1 = alloca [5001 x i64], align 8
  %v0 = alloca [40008 x i8], align 8
  %v7 = alloca [40008 x i8], align 8
  %v1 = getelementptr inbounds i8, ptr %v0, i64 8
  %v3 = getelementptr inbounds [8 x i8], ptr %v1, i64 4999
  store i64 7, ptr %v3, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.0, ptr align 1 %v0, i64 40008, i1 false)
  %t.2 = call i64 @big_last(ptr noundef byval([5001 x i64]) align 8 %t.0)
  %v5 = freeze i64 %t.2
  call fastcc void @f.print_line(i64 noundef %v5)
  %v6 = load i64, ptr %v3, align 8
  call fastcc void @f.print_line(i64 noundef %v6)
  call void @big_of(ptr sret([5001 x i64]) align 8 %t.1, i64 noundef 4)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v7, ptr align 1 %t.1, i64 40008, i1 false)
  %v9 = getelementptr inbounds i8, ptr %v7, i64 0
  %v10 = load i64, ptr %v9, align 8
  %v11 = getelementptr inbounds i8, ptr %v7, i64 8
  %v12 = getelementptr inbounds [8 x i8], ptr %v11, i64 4999
  %v13 = load i64, ptr %v12, align 8
  %v14 = add nuw i64 %v10, %v13
  call fastcc void @f.print_line(i64 noundef %v14)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
