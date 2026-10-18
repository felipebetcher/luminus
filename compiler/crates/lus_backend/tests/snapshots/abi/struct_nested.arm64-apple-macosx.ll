; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"here\00"
@s.1 = private constant [4 x i8] c"bad\00"

declare i32 @putchar(i32 noundef)
declare i32 @puts(ptr noundef)
declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i64 @lus_read_cell([2 x i64] noundef)
declare void @lus_nest(ptr sret([3 x i64]) align 8, ptr noundef)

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

; function same
define internal fastcc void @f.same(ptr noundef %v0, ptr noundef %v1) nounwind {
b0:
  %v2 = icmp ne ptr %v0, %v1
  br i1 %v2, label %b2, label %b1
b1:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
b2:
  %t.2 = call i32 @puts(ptr noundef @s.1)
  %t.3 = freeze i32 %t.2
  %v6 = sext i32 %t.3 to i64
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca [2 x i64], align 8
  %t.1 = alloca [3 x i64], align 8
  %t.2 = alloca [3 x i64], align 8
  %t.3 = call ptr @malloc(i64 noundef 8)
  %v1 = freeze ptr %t.3
  store i64 41, ptr %v1, align 8
  store i64 1, ptr %t.0, align 8
  %t.4 = getelementptr i8, ptr %t.0, i64 8
  store ptr %v1, ptr %t.4, align 8
  %t.5 = load i64, ptr %t.0, align 8
  %t.6 = freeze i64 %t.5
  %t.7 = getelementptr i8, ptr %t.0, i64 8
  %t.8 = load i64, ptr %t.7, align 8
  %t.9 = freeze i64 %t.8
  %t.10 = insertvalue [2 x i64] poison, i64 %t.6, 0
  %t.11 = insertvalue [2 x i64] %t.10, i64 %t.9, 1
  %t.12 = call i64 @lus_read_cell([2 x i64] noundef %t.11)
  %v4 = freeze i64 %t.12
  call fastcc void @f.print_line(i64 noundef %v4)
  store i64 5, ptr %t.1, align 8
  %t.13 = getelementptr i8, ptr %t.1, i64 8
  store i64 2, ptr %t.13, align 8
  %t.14 = getelementptr i8, ptr %t.1, i64 16
  store ptr %v1, ptr %t.14, align 8
  call void @lus_nest(ptr sret([3 x i64]) align 8 %t.2, ptr noundef %t.1)
  %t.15 = load i64, ptr %t.2, align 8
  %v7 = freeze i64 %t.15
  %t.17 = getelementptr i8, ptr %t.2, i64 8
  %t.16 = load i64, ptr %t.17, align 8
  %v8 = freeze i64 %t.16
  %t.19 = getelementptr i8, ptr %t.2, i64 16
  %t.18 = load ptr, ptr %t.19, align 8
  %v9 = freeze ptr %t.18
  call fastcc void @f.print_line(i64 noundef %v7)
  call fastcc void @f.print_line(i64 noundef %v8)
  call fastcc void @f.same(ptr noundef %v9, ptr noundef %v1)
  call void @free(ptr noundef %v1)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
