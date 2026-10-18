; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)
declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i64 @lus_after_six(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef)
declare i64 @lus_after_five(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef)
declare i64 @lus_compete(i64 noundef, i64 noundef, i64 noundef, i64 noundef, [2 x i64] noundef, [2 x i64] noundef, i64 noundef)
declare i64 @lus_one_after_six(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef)
declare i64 @lus_cell_after_six(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, ptr noundef)
declare i64 @lus_flag_after_six(i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef)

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
  %t.4 = alloca [1 x i64], align 8
  %t.5 = alloca [1 x i64], align 8
  %t.6 = alloca [1 x i64], align 8
  store i64 3, ptr %t.0, align 8
  %t.7 = getelementptr i8, ptr %t.0, i64 8
  store i64 3, ptr %t.7, align 8
  %t.8 = load i64, ptr %t.0, align 8
  %t.9 = freeze i64 %t.8
  %t.10 = getelementptr i8, ptr %t.0, i64 8
  %t.11 = load i64, ptr %t.10, align 8
  %t.12 = freeze i64 %t.11
  %t.13 = insertvalue [2 x i64] poison, i64 %t.9, 0
  %t.14 = insertvalue [2 x i64] %t.13, i64 %t.12, 1
  %t.15 = call i64 @lus_after_six(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, i64 noundef 6, [2 x i64] noundef %t.14)
  %v7 = freeze i64 %t.15
  call fastcc void @f.print_line(i64 noundef %v7)
  store i64 3, ptr %t.1, align 8
  %t.16 = getelementptr i8, ptr %t.1, i64 8
  store i64 3, ptr %t.16, align 8
  %t.17 = load i64, ptr %t.1, align 8
  %t.18 = freeze i64 %t.17
  %t.19 = getelementptr i8, ptr %t.1, i64 8
  %t.20 = load i64, ptr %t.19, align 8
  %t.21 = freeze i64 %t.20
  %t.22 = insertvalue [2 x i64] poison, i64 %t.18, 0
  %t.23 = insertvalue [2 x i64] %t.22, i64 %t.21, 1
  %t.24 = call i64 @lus_after_five(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, [2 x i64] noundef %t.23)
  %v8 = freeze i64 %t.24
  call fastcc void @f.print_line(i64 noundef %v8)
  store i64 1, ptr %t.2, align 8
  %t.25 = getelementptr i8, ptr %t.2, i64 8
  store i64 2, ptr %t.25, align 8
  %t.26 = load i64, ptr %t.2, align 8
  %t.27 = freeze i64 %t.26
  %t.28 = getelementptr i8, ptr %t.2, i64 8
  %t.29 = load i64, ptr %t.28, align 8
  %t.30 = freeze i64 %t.29
  %t.31 = insertvalue [2 x i64] poison, i64 %t.27, 0
  %t.32 = insertvalue [2 x i64] %t.31, i64 %t.30, 1
  store i64 3, ptr %t.3, align 8
  %t.33 = getelementptr i8, ptr %t.3, i64 8
  store i64 4, ptr %t.33, align 8
  %t.34 = load i64, ptr %t.3, align 8
  %t.35 = freeze i64 %t.34
  %t.36 = getelementptr i8, ptr %t.3, i64 8
  %t.37 = load i64, ptr %t.36, align 8
  %t.38 = freeze i64 %t.37
  %t.39 = insertvalue [2 x i64] poison, i64 %t.35, 0
  %t.40 = insertvalue [2 x i64] %t.39, i64 %t.38, 1
  %t.41 = call i64 @lus_compete(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, [2 x i64] noundef %t.32, [2 x i64] noundef %t.40, i64 noundef 7)
  %v9 = freeze i64 %t.41
  call fastcc void @f.print_line(i64 noundef %v9)
  %t.42 = call ptr @malloc(i64 noundef 8)
  %v11 = freeze ptr %t.42
  store i64 100, ptr %v11, align 8
  store i64 7, ptr %t.4, align 8
  %t.43 = load i64, ptr %t.4, align 8
  %t.44 = freeze i64 %t.43
  %t.45 = call i64 @lus_one_after_six(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, i64 noundef 6, i64 noundef %t.44)
  %v13 = freeze i64 %t.45
  call fastcc void @f.print_line(i64 noundef %v13)
  store ptr %v11, ptr %t.5, align 8
  %t.46 = load ptr, ptr %t.5, align 8
  %t.47 = freeze ptr %t.46
  %t.48 = call i64 @lus_cell_after_six(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, i64 noundef 6, ptr noundef %t.47)
  %v14 = freeze i64 %t.48
  call fastcc void @f.print_line(i64 noundef %v14)
  %t.49 = zext i1 true to i64
  store i64 %t.49, ptr %t.6, align 8
  %t.50 = load i64, ptr %t.6, align 8
  %t.51 = freeze i64 %t.50
  %t.52 = call i64 @lus_flag_after_six(i64 noundef 1, i64 noundef 2, i64 noundef 3, i64 noundef 4, i64 noundef 5, i64 noundef 6, i64 noundef %t.51)
  %v16 = freeze i64 %t.52
  call fastcc void @f.print_line(i64 noundef %v16)
  call void @free(ptr noundef %v11)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
