; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [3 x i8] c"ab\00"

declare i64 @lus_pair_sum([2 x i64] noundef)
declare [2 x i64] @lus_pair_swap([2 x i64] noundef)
declare i64 @lus_addresses_in_order([2 x ptr] noundef)
declare i64 @lus_triple_sum(ptr noundef)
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

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca [2 x i64], align 8
  %t.1 = alloca [2 x i64], align 8
  %t.2 = alloca [2 x i64], align 8
  %t.3 = alloca [2 x i64], align 8
  %t.4 = alloca [3 x i64], align 8
  store i64 10, ptr %t.0, align 8
  %t.5 = getelementptr i8, ptr %t.0, i64 8
  store i64 20, ptr %t.5, align 8
  %t.6 = load i64, ptr %t.0, align 8
  %t.7 = freeze i64 %t.6
  %t.8 = getelementptr i8, ptr %t.0, i64 8
  %t.9 = load i64, ptr %t.8, align 8
  %t.10 = freeze i64 %t.9
  %t.11 = insertvalue [2 x i64] poison, i64 %t.7, 0
  %t.12 = insertvalue [2 x i64] %t.11, i64 %t.10, 1
  %t.13 = call i64 @lus_pair_sum([2 x i64] noundef %t.12)
  %v2 = freeze i64 %t.13
  call fastcc void @f.print_line(i64 noundef %v2)
  store i64 10, ptr %t.1, align 8
  %t.14 = getelementptr i8, ptr %t.1, i64 8
  store i64 20, ptr %t.14, align 8
  %t.15 = load i64, ptr %t.1, align 8
  %t.16 = freeze i64 %t.15
  %t.17 = getelementptr i8, ptr %t.1, i64 8
  %t.18 = load i64, ptr %t.17, align 8
  %t.19 = freeze i64 %t.18
  %t.20 = insertvalue [2 x i64] poison, i64 %t.16, 0
  %t.21 = insertvalue [2 x i64] %t.20, i64 %t.19, 1
  %t.22 = call [2 x i64] @lus_pair_swap([2 x i64] noundef %t.21)
  %t.23 = extractvalue [2 x i64] %t.22, 0
  %t.24 = freeze i64 %t.23
  store i64 %t.24, ptr %t.2, align 8
  %t.25 = extractvalue [2 x i64] %t.22, 1
  %t.26 = freeze i64 %t.25
  %t.27 = getelementptr i8, ptr %t.2, i64 8
  store i64 %t.26, ptr %t.27, align 8
  %t.28 = load i64, ptr %t.2, align 8
  %v3 = freeze i64 %t.28
  %t.30 = getelementptr i8, ptr %t.2, i64 8
  %t.29 = load i64, ptr %t.30, align 8
  %v4 = freeze i64 %t.29
  call fastcc void @f.print_line(i64 noundef %v3)
  call fastcc void @f.print_line(i64 noundef %v4)
  %v7 = getelementptr [8 x i8], ptr @s.0, i64 1
  store ptr @s.0, ptr %t.3, align 8
  %t.31 = getelementptr i8, ptr %t.3, i64 8
  store ptr %v7, ptr %t.31, align 8
  %t.32 = load ptr, ptr %t.3, align 8
  %t.33 = freeze ptr %t.32
  %t.34 = getelementptr i8, ptr %t.3, i64 8
  %t.35 = load ptr, ptr %t.34, align 8
  %t.36 = freeze ptr %t.35
  %t.37 = insertvalue [2 x ptr] poison, ptr %t.33, 0
  %t.38 = insertvalue [2 x ptr] %t.37, ptr %t.36, 1
  %t.39 = call i64 @lus_addresses_in_order([2 x ptr] noundef %t.38)
  %v8 = freeze i64 %t.39
  call fastcc void @f.print_line(i64 noundef %v8)
  store i64 10, ptr %t.4, align 8
  %t.40 = getelementptr i8, ptr %t.4, i64 8
  store i64 20, ptr %t.40, align 8
  %t.41 = getelementptr i8, ptr %t.4, i64 16
  store i64 30, ptr %t.41, align 8
  %t.42 = call i64 @lus_triple_sum(ptr noundef %t.4)
  %v10 = freeze i64 %t.42
  call fastcc void @f.print_line(i64 noundef %v10)
  call fastcc void @f.print_line(i64 noundef 24)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
