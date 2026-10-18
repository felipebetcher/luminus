; the LLVM IR of a Luminus program
target triple = "x86_64-unknown-linux-gnu"

declare i32 @putchar(i32 noundef)
declare i64 @lus_w1(i64 noundef)
declare { i64, i64 } @lus_w2(i64 noundef, i64 noundef)
declare void @lus_w3(ptr sret([3 x i64]) align 8, ptr noundef byval([3 x i64]) align 8)
declare void @lus_w4(ptr sret([4 x i64]) align 8, ptr noundef byval([4 x i64]) align 8)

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
  %t.0 = alloca [1 x i64], align 8
  %t.1 = alloca [1 x i64], align 8
  %t.2 = alloca [2 x i64], align 8
  %t.3 = alloca [2 x i64], align 8
  %t.4 = alloca [3 x i64], align 8
  %t.5 = alloca [3 x i64], align 8
  %t.6 = alloca [4 x i64], align 8
  %t.7 = alloca [4 x i64], align 8
  store i64 1, ptr %t.0, align 8
  %t.8 = load i64, ptr %t.0, align 8
  %t.9 = freeze i64 %t.8
  %t.10 = call i64 @lus_w1(i64 noundef %t.9)
  %t.11 = freeze i64 %t.10
  store i64 %t.11, ptr %t.1, align 8
  %t.12 = load i64, ptr %t.1, align 8
  %v4 = freeze i64 %t.12
  call fastcc void @f.print_line(i64 noundef %v4)
  store i64 1, ptr %t.2, align 8
  %t.13 = getelementptr i8, ptr %t.2, i64 8
  store i64 2, ptr %t.13, align 8
  %t.14 = load i64, ptr %t.2, align 8
  %t.15 = freeze i64 %t.14
  %t.16 = getelementptr i8, ptr %t.2, i64 8
  %t.17 = load i64, ptr %t.16, align 8
  %t.18 = freeze i64 %t.17
  %t.19 = call { i64, i64 } @lus_w2(i64 noundef %t.15, i64 noundef %t.18)
  %t.20 = extractvalue { i64, i64 } %t.19, 0
  %t.21 = freeze i64 %t.20
  store i64 %t.21, ptr %t.3, align 8
  %t.22 = extractvalue { i64, i64 } %t.19, 1
  %t.23 = freeze i64 %t.22
  %t.24 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.23, ptr %t.24, align 8
  %t.25 = load i64, ptr %t.3, align 8
  %v5 = freeze i64 %t.25
  %t.27 = getelementptr i8, ptr %t.3, i64 8
  %t.26 = load i64, ptr %t.27, align 8
  %v6 = freeze i64 %t.26
  call fastcc void @f.print_line(i64 noundef %v5)
  call fastcc void @f.print_line(i64 noundef %v6)
  store i64 1, ptr %t.4, align 8
  %t.28 = getelementptr i8, ptr %t.4, i64 8
  store i64 2, ptr %t.28, align 8
  %t.29 = getelementptr i8, ptr %t.4, i64 16
  store i64 3, ptr %t.29, align 8
  call void @lus_w3(ptr sret([3 x i64]) align 8 %t.5, ptr noundef byval([3 x i64]) align 8 %t.4)
  %t.30 = load i64, ptr %t.5, align 8
  %v7 = freeze i64 %t.30
  %t.32 = getelementptr i8, ptr %t.5, i64 8
  %t.31 = load i64, ptr %t.32, align 8
  %v8 = freeze i64 %t.31
  %t.34 = getelementptr i8, ptr %t.5, i64 16
  %t.33 = load i64, ptr %t.34, align 8
  %v9 = freeze i64 %t.33
  call fastcc void @f.print_line(i64 noundef %v7)
  call fastcc void @f.print_line(i64 noundef %v8)
  call fastcc void @f.print_line(i64 noundef %v9)
  store i64 1, ptr %t.6, align 8
  %t.35 = getelementptr i8, ptr %t.6, i64 8
  store i64 2, ptr %t.35, align 8
  %t.36 = getelementptr i8, ptr %t.6, i64 16
  store i64 3, ptr %t.36, align 8
  %t.37 = getelementptr i8, ptr %t.6, i64 24
  store i64 4, ptr %t.37, align 8
  call void @lus_w4(ptr sret([4 x i64]) align 8 %t.7, ptr noundef byval([4 x i64]) align 8 %t.6)
  %t.38 = load i64, ptr %t.7, align 8
  %v10 = freeze i64 %t.38
  %t.40 = getelementptr i8, ptr %t.7, i64 8
  %t.39 = load i64, ptr %t.40, align 8
  %v11 = freeze i64 %t.39
  %t.42 = getelementptr i8, ptr %t.7, i64 16
  %t.41 = load i64, ptr %t.42, align 8
  %v12 = freeze i64 %t.41
  %t.44 = getelementptr i8, ptr %t.7, i64 24
  %t.43 = load i64, ptr %t.44, align 8
  %v13 = freeze i64 %t.43
  call fastcc void @f.print_line(i64 noundef %v10)
  call fastcc void @f.print_line(i64 noundef %v11)
  call fastcc void @f.print_line(i64 noundef %v12)
  call fastcc void @f.print_line(i64 noundef %v13)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
