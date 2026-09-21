; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)
declare i64 @lus_after_six(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef)
declare i64 @lus_after_five(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef)
declare i64 @lus_compete(i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef, [2 x i64] noundef, i64 noundef)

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
  %t.0 = alloca [2 x i64], align 8
  %t.1 = alloca [2 x i64], align 8
  %t.2 = alloca [2 x i64], align 8
  %t.3 = alloca [2 x i64], align 8
  store i64 3, ptr %t.0
  %t.4 = getelementptr i8, ptr %t.0, i64 8
  store i64 3, ptr %t.4
  %t.5 = load i64, ptr %t.0
  %t.6 = freeze i64 %t.5
  %t.7 = getelementptr i8, ptr %t.0, i64 8
  %t.8 = load i64, ptr %t.7
  %t.9 = freeze i64 %t.8
  %t.10 = insertvalue [2 x i64] poison, i64 %t.6, 0
  %t.11 = insertvalue [2 x i64] %t.10, i64 %t.9, 1
  %t.12 = call i64 @lus_after_six(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, i64 noundef 6, [2 x i64] noundef %t.11)
  %v7 = freeze i64 %t.12
  call fastcc void @f.print_line(i64 noundef %v7)
  store i64 3, ptr %t.1
  %t.13 = getelementptr i8, ptr %t.1, i64 8
  store i64 3, ptr %t.13
  %t.14 = load i64, ptr %t.1
  %t.15 = freeze i64 %t.14
  %t.16 = getelementptr i8, ptr %t.1, i64 8
  %t.17 = load i64, ptr %t.16
  %t.18 = freeze i64 %t.17
  %t.19 = insertvalue [2 x i64] poison, i64 %t.15, 0
  %t.20 = insertvalue [2 x i64] %t.19, i64 %t.18, 1
  %t.21 = call i64 @lus_after_five(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, [2 x i64] noundef %t.20)
  %v8 = freeze i64 %t.21
  call fastcc void @f.print_line(i64 noundef %v8)
  store i64 1, ptr %t.2
  %t.22 = getelementptr i8, ptr %t.2, i64 8
  store i64 2, ptr %t.22
  %t.23 = load i64, ptr %t.2
  %t.24 = freeze i64 %t.23
  %t.25 = getelementptr i8, ptr %t.2, i64 8
  %t.26 = load i64, ptr %t.25
  %t.27 = freeze i64 %t.26
  %t.28 = insertvalue [2 x i64] poison, i64 %t.24, 0
  %t.29 = insertvalue [2 x i64] %t.28, i64 %t.27, 1
  store i64 3, ptr %t.3
  %t.30 = getelementptr i8, ptr %t.3, i64 8
  store i64 4, ptr %t.30
  %t.31 = load i64, ptr %t.3
  %t.32 = freeze i64 %t.31
  %t.33 = getelementptr i8, ptr %t.3, i64 8
  %t.34 = load i64, ptr %t.33
  %t.35 = freeze i64 %t.34
  %t.36 = insertvalue [2 x i64] poison, i64 %t.32, 0
  %t.37 = insertvalue [2 x i64] %t.36, i64 %t.35, 1
  %t.38 = call i64 @lus_compete(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, [2 x i64] noundef %t.29, [2 x i64] noundef %t.37, i64 noundef 7)
  %v9 = freeze i64 %t.38
  call fastcc void @f.print_line(i64 noundef %v9)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
