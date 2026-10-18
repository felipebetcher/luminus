; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)
declare i64 @lus_w1(i64 noundef)
declare [2 x i64] @lus_w2([2 x i64] noundef)
declare void @lus_w3(ptr sret([3 x i64]) align 8, ptr noundef)
declare void @lus_w4(ptr sret([4 x i64]) align 8, ptr noundef)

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
  %t.19 = insertvalue [2 x i64] poison, i64 %t.15, 0
  %t.20 = insertvalue [2 x i64] %t.19, i64 %t.18, 1
  %t.21 = call [2 x i64] @lus_w2([2 x i64] noundef %t.20)
  %t.22 = extractvalue [2 x i64] %t.21, 0
  %t.23 = freeze i64 %t.22
  store i64 %t.23, ptr %t.3, align 8
  %t.24 = extractvalue [2 x i64] %t.21, 1
  %t.25 = freeze i64 %t.24
  %t.26 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.25, ptr %t.26, align 8
  %t.27 = load i64, ptr %t.3, align 8
  %v5 = freeze i64 %t.27
  %t.29 = getelementptr i8, ptr %t.3, i64 8
  %t.28 = load i64, ptr %t.29, align 8
  %v6 = freeze i64 %t.28
  call fastcc void @f.print_line(i64 noundef %v5)
  call fastcc void @f.print_line(i64 noundef %v6)
  store i64 1, ptr %t.4, align 8
  %t.30 = getelementptr i8, ptr %t.4, i64 8
  store i64 2, ptr %t.30, align 8
  %t.31 = getelementptr i8, ptr %t.4, i64 16
  store i64 3, ptr %t.31, align 8
  call void @lus_w3(ptr sret([3 x i64]) align 8 %t.5, ptr noundef %t.4)
  %t.32 = load i64, ptr %t.5, align 8
  %v7 = freeze i64 %t.32
  %t.34 = getelementptr i8, ptr %t.5, i64 8
  %t.33 = load i64, ptr %t.34, align 8
  %v8 = freeze i64 %t.33
  %t.36 = getelementptr i8, ptr %t.5, i64 16
  %t.35 = load i64, ptr %t.36, align 8
  %v9 = freeze i64 %t.35
  call fastcc void @f.print_line(i64 noundef %v7)
  call fastcc void @f.print_line(i64 noundef %v8)
  call fastcc void @f.print_line(i64 noundef %v9)
  store i64 1, ptr %t.6, align 8
  %t.37 = getelementptr i8, ptr %t.6, i64 8
  store i64 2, ptr %t.37, align 8
  %t.38 = getelementptr i8, ptr %t.6, i64 16
  store i64 3, ptr %t.38, align 8
  %t.39 = getelementptr i8, ptr %t.6, i64 24
  store i64 4, ptr %t.39, align 8
  call void @lus_w4(ptr sret([4 x i64]) align 8 %t.7, ptr noundef %t.6)
  %t.40 = load i64, ptr %t.7, align 8
  %v10 = freeze i64 %t.40
  %t.42 = getelementptr i8, ptr %t.7, i64 8
  %t.41 = load i64, ptr %t.42, align 8
  %v11 = freeze i64 %t.41
  %t.44 = getelementptr i8, ptr %t.7, i64 16
  %t.43 = load i64, ptr %t.44, align 8
  %v12 = freeze i64 %t.43
  %t.46 = getelementptr i8, ptr %t.7, i64 24
  %t.45 = load i64, ptr %t.46, align 8
  %v13 = freeze i64 %t.45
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
