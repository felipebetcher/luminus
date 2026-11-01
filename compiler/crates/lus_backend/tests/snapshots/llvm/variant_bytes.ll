; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [3 x i8] c"ok\00"
@s.1 = private constant [4 x i8] c"bad\00"
@s.2 = private constant [5 x i8] c"none\00"
@s.3 = private constant [5 x i8] c"here\00"

declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i32 @puts(ptr noundef)
declare i32 @putchar(i32 noundef)
declare i64 @c_option_size()
declare void @c_option_write(ptr noundef, i64 noundef, i64 noundef)
declare i64 @c_option_tag(ptr noundef)
declare i64 @c_option_word(ptr noundef)
declare i64 @c_mixed_size()
declare void @c_mixed_write_both(ptr noundef, i64 noundef, ptr noundef)
declare void @c_mixed_write_swapped(ptr noundef, ptr noundef, i64 noundef)
declare i64 @c_mixed_tag(ptr noundef)
declare i64 @c_mixed_both_left(ptr noundef)
declare ptr @c_mixed_both_right(ptr noundef)
declare ptr @c_mixed_swapped_left(ptr noundef)
declare i64 @c_mixed_swapped_right(ptr noundef)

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

; function agree
define internal fastcc void @f.agree(i64 noundef %v0, i64 noundef %v1) nounwind {
b0:
  %v2 = icmp ne i64 %v0, %v1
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

; function same
define internal fastcc void @f.same(ptr noundef %v0, ptr noundef %v1) nounwind {
b0:
  %v2 = icmp ne ptr %v0, %v1
  br i1 %v2, label %b2, label %b1
b1:
  %t.0 = call i32 @puts(ptr noundef @s.3)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
b2:
  %t.2 = call i32 @puts(ptr noundef @s.1)
  %t.3 = freeze i32 %t.2
  %v6 = sext i32 %t.3 to i64
  ret void
}

; function show_option
define internal fastcc void @f.show_option(i64 noundef %v0.0, i64 %v0.1) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b2
  ]
b0.arm0:
  br label %b1
b0.missing:
  unreachable
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v1)
  ret void
b2:
  %t.0 = call i32 @puts(ptr noundef @s.2)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  ret void
}

; function show_mixed
define internal fastcc void @f.show_mixed(i64 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2, ptr noundef %v1) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b0.arm1
  ]
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
b0.missing:
  unreachable
b1:
  %v2 = phi i64 [ %v0.1, %b0.arm0 ]
  %v3 = phi ptr [ %v0.2, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v2)
  call fastcc void @f.same(ptr noundef %v3, ptr noundef %v1)
  ret void
b2:
  %v4 = phi ptr [ %v0.2, %b0.arm1 ]
  %v5 = phi i64 [ %v0.1, %b0.arm1 ]
  call fastcc void @f.same(ptr noundef %v4, ptr noundef %v1)
  call fastcc void @f.print_line(i64 noundef %v5)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call i64 @c_option_size()
  %v1 = freeze i64 %t.0
  call fastcc void @f.agree(i64 noundef 16, i64 noundef %v1)
  %t.1 = call i64 @c_mixed_size()
  %v3 = freeze i64 %t.1
  call fastcc void @f.agree(i64 noundef 24, i64 noundef %v3)
  %t.2 = call ptr @malloc(i64 noundef 64)
  %v5 = freeze ptr %t.2
  call void @c_option_write(ptr noundef %v5, i64 noundef 0, i64 noundef 42)
  %t.3 = load i8, ptr %v5, align 1
  %t.4 = freeze i8 %t.3
  %v8.0 = zext i8 %t.4 to i64
  %t.5 = getelementptr i8, ptr %v5, i64 8
  %t.6 = load i64, ptr %t.5, align 8
  %v8.1 = freeze i64 %t.6
  call fastcc void @f.show_option(i64 noundef %v8.0, i64 %v8.1)
  call void @c_option_write(ptr noundef %v5, i64 noundef 1, i64 noundef 0)
  %t.7 = load i8, ptr %v5, align 1
  %t.8 = freeze i8 %t.7
  %v10.0 = zext i8 %t.8 to i64
  %t.9 = getelementptr i8, ptr %v5, i64 8
  %t.10 = load i64, ptr %t.9, align 8
  %v10.1 = freeze i64 %t.10
  call fastcc void @f.show_option(i64 noundef %v10.0, i64 %v10.1)
  %t.11 = trunc i64 0 to i8
  store i8 %t.11, ptr %v5, align 1
  %t.12 = getelementptr i8, ptr %v5, i64 8
  store i64 7, ptr %t.12, align 8
  %t.13 = call i64 @c_option_tag(ptr noundef %v5)
  %v13 = freeze i64 %t.13
  call fastcc void @f.print_line(i64 noundef %v13)
  %t.14 = call i64 @c_option_word(ptr noundef %v5)
  %v14 = freeze i64 %t.14
  call fastcc void @f.print_line(i64 noundef %v14)
  %t.15 = trunc i64 1 to i8
  store i8 %t.15, ptr %v5, align 1
  %t.16 = getelementptr i8, ptr %v5, i64 8
  store i64 poison, ptr %t.16, align 8
  %t.17 = call i64 @c_option_tag(ptr noundef %v5)
  %v16 = freeze i64 %t.17
  call fastcc void @f.print_line(i64 noundef %v16)
  call void @c_mixed_write_both(ptr noundef %v5, i64 noundef 9, ptr noundef %v5)
  %t.18 = load i8, ptr %v5, align 1
  %t.19 = freeze i8 %t.18
  %v18.0 = zext i8 %t.19 to i64
  switch i64 %v18.0, label %b0.i30.ctor0 [
    i64 1, label %b0.i30.ctor1
  ]
b0.i30.ctor0:
  %t.21 = getelementptr i8, ptr %v5, i64 8
  %t.20 = load i64, ptr %t.21, align 8
  %t.23 = getelementptr i8, ptr %v5, i64 16
  %t.22 = load ptr, ptr %t.23, align 8
  br label %b0.i30.join
b0.i30.ctor1:
  %t.25 = getelementptr i8, ptr %v5, i64 8
  %t.24 = load ptr, ptr %t.25, align 8
  %t.27 = getelementptr i8, ptr %v5, i64 16
  %t.26 = load i64, ptr %t.27, align 8
  br label %b0.i30.join
b0.i30.join:
  %v18.1 = phi i64 [ %t.20, %b0.i30.ctor0 ], [ %t.26, %b0.i30.ctor1 ]
  %v18.2 = phi ptr [ %t.22, %b0.i30.ctor0 ], [ %t.24, %b0.i30.ctor1 ]
  call fastcc void @f.show_mixed(i64 noundef %v18.0, i64 noundef %v18.1, ptr noundef %v18.2, ptr noundef %v5)
  call void @c_mixed_write_swapped(ptr noundef %v5, ptr noundef %v5, i64 noundef 10)
  %t.28 = load i8, ptr %v5, align 1
  %t.29 = freeze i8 %t.28
  %v20.0 = zext i8 %t.29 to i64
  switch i64 %v20.0, label %b0.i34.ctor0 [
    i64 1, label %b0.i34.ctor1
  ]
b0.i34.ctor0:
  %t.31 = getelementptr i8, ptr %v5, i64 8
  %t.30 = load i64, ptr %t.31, align 8
  %t.33 = getelementptr i8, ptr %v5, i64 16
  %t.32 = load ptr, ptr %t.33, align 8
  br label %b0.i34.join
b0.i34.ctor1:
  %t.35 = getelementptr i8, ptr %v5, i64 8
  %t.34 = load ptr, ptr %t.35, align 8
  %t.37 = getelementptr i8, ptr %v5, i64 16
  %t.36 = load i64, ptr %t.37, align 8
  br label %b0.i34.join
b0.i34.join:
  %v20.1 = phi i64 [ %t.30, %b0.i34.ctor0 ], [ %t.36, %b0.i34.ctor1 ]
  %v20.2 = phi ptr [ %t.32, %b0.i34.ctor0 ], [ %t.34, %b0.i34.ctor1 ]
  call fastcc void @f.show_mixed(i64 noundef %v20.0, i64 noundef %v20.1, ptr noundef %v20.2, ptr noundef %v5)
  %t.38 = trunc i64 0 to i8
  store i8 %t.38, ptr %v5, align 1
  switch i64 0, label %b0.i38.ctor0 [
    i64 1, label %b0.i38.ctor1
  ]
b0.i38.ctor0:
  %t.39 = getelementptr i8, ptr %v5, i64 8
  store i64 3, ptr %t.39, align 8
  %t.40 = getelementptr i8, ptr %v5, i64 16
  store ptr %v5, ptr %t.40, align 8
  br label %b0.i38.join
b0.i38.ctor1:
  %t.41 = getelementptr i8, ptr %v5, i64 8
  store ptr %v5, ptr %t.41, align 8
  %t.42 = getelementptr i8, ptr %v5, i64 16
  store i64 3, ptr %t.42, align 8
  br label %b0.i38.join
b0.i38.join:
  %t.43 = call i64 @c_mixed_tag(ptr noundef %v5)
  %v23 = freeze i64 %t.43
  call fastcc void @f.print_line(i64 noundef %v23)
  %t.44 = call i64 @c_mixed_both_left(ptr noundef %v5)
  %v24 = freeze i64 %t.44
  call fastcc void @f.print_line(i64 noundef %v24)
  %t.45 = call ptr @c_mixed_both_right(ptr noundef %v5)
  %v25 = freeze ptr %t.45
  call fastcc void @f.same(ptr noundef %v25, ptr noundef %v5)
  %t.46 = trunc i64 1 to i8
  store i8 %t.46, ptr %v5, align 1
  switch i64 1, label %b0.i47.ctor0 [
    i64 1, label %b0.i47.ctor1
  ]
b0.i47.ctor0:
  %t.47 = getelementptr i8, ptr %v5, i64 8
  store i64 4, ptr %t.47, align 8
  %t.48 = getelementptr i8, ptr %v5, i64 16
  store ptr %v5, ptr %t.48, align 8
  br label %b0.i47.join
b0.i47.ctor1:
  %t.49 = getelementptr i8, ptr %v5, i64 8
  store ptr %v5, ptr %t.49, align 8
  %t.50 = getelementptr i8, ptr %v5, i64 16
  store i64 4, ptr %t.50, align 8
  br label %b0.i47.join
b0.i47.join:
  %t.51 = call i64 @c_mixed_tag(ptr noundef %v5)
  %v28 = freeze i64 %t.51
  call fastcc void @f.print_line(i64 noundef %v28)
  %t.52 = call ptr @c_mixed_swapped_left(ptr noundef %v5)
  %v29 = freeze ptr %t.52
  call fastcc void @f.same(ptr noundef %v29, ptr noundef %v5)
  %t.53 = call i64 @c_mixed_swapped_right(ptr noundef %v5)
  %v30 = freeze i64 %t.53
  call fastcc void @f.print_line(i64 noundef %v30)
  call void @free(ptr noundef %v5)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
