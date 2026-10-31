; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"none\00"
@s.1 = private constant [5 x i8] c"here\00"
@s.2 = private constant [8 x i8] c"nowhere\00"
@s.3 = private constant [4 x i8] c"bad\00"
@s.4 = private constant [5 x i8] c"left\00"
@s.5 = private constant [6 x i8] c"right\00"
@s.6 = private constant [5 x i8] c"both\00"
@s.7 = private constant [8 x i8] c"swapped\00"
@s.8 = private constant [8 x i8] c"nothing\00"

declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i32 @puts(ptr noundef)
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

; function same
define internal fastcc void @f.same(ptr noundef %v0, ptr noundef %v1) nounwind {
b0:
  %v2 = icmp ne ptr %v0, %v1
  br i1 %v2, label %b2, label %b1
b1:
  %t.0 = call i32 @puts(ptr noundef @s.1)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
b2:
  %t.2 = call i32 @puts(ptr noundef @s.3)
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
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  ret void
}

; function show_ptr
define internal fastcc void @f.show_ptr(ptr noundef %v0, ptr noundef %v1) nounwind {
b0:
  %t.0 = icmp eq ptr %v0, null
  br i1 %t.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
b1:
  %v2 = phi ptr [ %v0, %b0.arm0 ]
  call fastcc void @f.same(ptr noundef %v2, ptr noundef %v1)
  ret void
b2:
  %t.1 = call i32 @puts(ptr noundef @s.2)
  %t.2 = freeze i32 %t.1
  %v4 = sext i32 %t.2 to i64
  ret void
}

; function show_sides
define internal fastcc void @f.show_sides(i64 noundef %v0.0, i64 noundef %v0.1) nounwind {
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
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  %t.0 = call i32 @puts(ptr noundef @s.4)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  call fastcc void @f.print_line(i64 noundef %v1)
  ret void
b2:
  %v4 = phi i64 [ %v0.1, %b0.arm1 ]
  %t.2 = call i32 @puts(ptr noundef @s.5)
  %t.3 = freeze i32 %t.2
  %v6 = sext i32 %t.3 to i64
  call fastcc void @f.print_line(i64 noundef %v4)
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
  %t.0 = call i32 @puts(ptr noundef @s.6)
  %t.1 = freeze i32 %t.0
  %v5 = sext i32 %t.1 to i64
  call fastcc void @f.print_line(i64 noundef %v2)
  call fastcc void @f.same(ptr noundef %v3, ptr noundef %v1)
  ret void
b2:
  %v6 = phi ptr [ %v0.2, %b0.arm1 ]
  %v7 = phi i64 [ %v0.1, %b0.arm1 ]
  %t.2 = call i32 @puts(ptr noundef @s.7)
  %t.3 = freeze i32 %t.2
  %v9 = sext i32 %t.3 to i64
  call fastcc void @f.same(ptr noundef %v6, ptr noundef %v1)
  call fastcc void @f.print_line(i64 noundef %v7)
  ret void
}

; function show_steps
define internal fastcc void @f.show_steps(i64 noundef %v0.0, i64 %v0.1, i64 %v0.2) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b0.arm0
    i64 1, label %b0.arm1
    i64 2, label %b3
  ]
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
b0.missing:
  unreachable
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v1)
  ret void
b2:
  %v2 = phi i64 [ %v0.1, %b0.arm1 ]
  %v3 = phi i64 [ %v0.2, %b0.arm1 ]
  call fastcc void @f.print_line(i64 noundef %v2)
  call fastcc void @f.print_line(i64 noundef %v3)
  ret void
b3:
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v5 = sext i32 %t.1 to i64
  ret void
}

; function show_deep
define internal fastcc void @f.show_deep(i64 noundef %v0.0, i64 %v0.1, i64 %v0.2) nounwind {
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
  %v1.0 = phi i64 [ %v0.1, %b0.arm0 ]
  %v1.1 = phi i64 [ %v0.2, %b0.arm0 ]
  call fastcc void @f.show_option(i64 noundef %v1.0, i64 %v1.1)
  ret void
b2:
  %t.0 = call i32 @puts(ptr noundef @s.8)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call ptr @malloc(i64 noundef 64)
  %v1 = freeze ptr %t.0
  %t.1 = trunc i64 0 to i8
  store i8 %t.1, ptr %v1, align 1
  %t.2 = getelementptr i8, ptr %v1, i64 8
  store i64 42, ptr %t.2, align 8
  %t.3 = load i8, ptr %v1, align 1
  %t.4 = freeze i8 %t.3
  %v4.0 = zext i8 %t.4 to i64
  %t.5 = getelementptr i8, ptr %v1, i64 8
  %t.6 = load i64, ptr %t.5, align 8
  %v4.1 = freeze i64 %t.6
  call fastcc void @f.show_option(i64 noundef %v4.0, i64 %v4.1)
  %t.7 = trunc i64 1 to i8
  store i8 %t.7, ptr %v1, align 1
  %t.8 = getelementptr i8, ptr %v1, i64 8
  store i64 poison, ptr %t.8, align 8
  %t.9 = load i8, ptr %v1, align 1
  %t.10 = freeze i8 %t.9
  %v6.0 = zext i8 %t.10 to i64
  %t.11 = getelementptr i8, ptr %v1, i64 8
  %t.12 = load i64, ptr %t.11, align 8
  %v6.1 = freeze i64 %t.12
  call fastcc void @f.show_option(i64 noundef %v6.0, i64 %v6.1)
  store ptr %v1, ptr %v1, align 8
  %v8 = load ptr, ptr %v1, align 8
  call fastcc void @f.show_ptr(ptr noundef %v8, ptr noundef %v1)
  store ptr null, ptr %v1, align 8
  %v10 = load ptr, ptr %v1, align 8
  call fastcc void @f.show_ptr(ptr noundef %v10, ptr noundef %v1)
  %t.13 = trunc i64 0 to i8
  store i8 %t.13, ptr %v1, align 1
  %t.14 = getelementptr i8, ptr %v1, i64 8
  store i64 7, ptr %t.14, align 8
  %t.15 = load i8, ptr %v1, align 1
  %t.16 = freeze i8 %t.15
  %v13.0 = zext i8 %t.16 to i64
  %t.17 = getelementptr i8, ptr %v1, i64 8
  %t.18 = load i64, ptr %t.17, align 8
  %v13.1 = freeze i64 %t.18
  call fastcc void @f.show_sides(i64 noundef %v13.0, i64 noundef %v13.1)
  %t.19 = trunc i64 1 to i8
  store i8 %t.19, ptr %v1, align 1
  %t.20 = getelementptr i8, ptr %v1, i64 8
  store i64 8, ptr %t.20, align 8
  %t.21 = load i8, ptr %v1, align 1
  %t.22 = freeze i8 %t.21
  %v16.0 = zext i8 %t.22 to i64
  %t.23 = getelementptr i8, ptr %v1, i64 8
  %t.24 = load i64, ptr %t.23, align 8
  %v16.1 = freeze i64 %t.24
  call fastcc void @f.show_sides(i64 noundef %v16.0, i64 noundef %v16.1)
  %t.25 = trunc i64 0 to i8
  store i8 %t.25, ptr %v1, align 1
  switch i64 0, label %b0.i31.ctor0 [
    i64 1, label %b0.i31.ctor1
  ]
b0.i31.ctor0:
  %t.26 = getelementptr i8, ptr %v1, i64 8
  store i64 9, ptr %t.26, align 8
  %t.27 = getelementptr i8, ptr %v1, i64 16
  store ptr %v1, ptr %t.27, align 8
  br label %b0.i31.join
b0.i31.ctor1:
  %t.28 = getelementptr i8, ptr %v1, i64 8
  store ptr %v1, ptr %t.28, align 8
  %t.29 = getelementptr i8, ptr %v1, i64 16
  store i64 9, ptr %t.29, align 8
  br label %b0.i31.join
b0.i31.join:
  %t.30 = load i8, ptr %v1, align 1
  %t.31 = freeze i8 %t.30
  %v19.0 = zext i8 %t.31 to i64
  switch i64 %v19.0, label %b0.i32.ctor0 [
    i64 1, label %b0.i32.ctor1
  ]
b0.i32.ctor0:
  %t.33 = getelementptr i8, ptr %v1, i64 8
  %t.32 = load i64, ptr %t.33, align 8
  %t.35 = getelementptr i8, ptr %v1, i64 16
  %t.34 = load ptr, ptr %t.35, align 8
  br label %b0.i32.join
b0.i32.ctor1:
  %t.37 = getelementptr i8, ptr %v1, i64 8
  %t.36 = load ptr, ptr %t.37, align 8
  %t.39 = getelementptr i8, ptr %v1, i64 16
  %t.38 = load i64, ptr %t.39, align 8
  br label %b0.i32.join
b0.i32.join:
  %v19.1 = phi i64 [ %t.32, %b0.i32.ctor0 ], [ %t.38, %b0.i32.ctor1 ]
  %v19.2 = phi ptr [ %t.34, %b0.i32.ctor0 ], [ %t.36, %b0.i32.ctor1 ]
  call fastcc void @f.show_mixed(i64 noundef %v19.0, i64 noundef %v19.1, ptr noundef %v19.2, ptr noundef %v1)
  %t.40 = trunc i64 1 to i8
  store i8 %t.40, ptr %v1, align 1
  switch i64 1, label %b0.i36.ctor0 [
    i64 1, label %b0.i36.ctor1
  ]
b0.i36.ctor0:
  %t.41 = getelementptr i8, ptr %v1, i64 8
  store i64 10, ptr %t.41, align 8
  %t.42 = getelementptr i8, ptr %v1, i64 16
  store ptr %v1, ptr %t.42, align 8
  br label %b0.i36.join
b0.i36.ctor1:
  %t.43 = getelementptr i8, ptr %v1, i64 8
  store ptr %v1, ptr %t.43, align 8
  %t.44 = getelementptr i8, ptr %v1, i64 16
  store i64 10, ptr %t.44, align 8
  br label %b0.i36.join
b0.i36.join:
  %t.45 = load i8, ptr %v1, align 1
  %t.46 = freeze i8 %t.45
  %v22.0 = zext i8 %t.46 to i64
  switch i64 %v22.0, label %b0.i37.ctor0 [
    i64 1, label %b0.i37.ctor1
  ]
b0.i37.ctor0:
  %t.48 = getelementptr i8, ptr %v1, i64 8
  %t.47 = load i64, ptr %t.48, align 8
  %t.50 = getelementptr i8, ptr %v1, i64 16
  %t.49 = load ptr, ptr %t.50, align 8
  br label %b0.i37.join
b0.i37.ctor1:
  %t.52 = getelementptr i8, ptr %v1, i64 8
  %t.51 = load ptr, ptr %t.52, align 8
  %t.54 = getelementptr i8, ptr %v1, i64 16
  %t.53 = load i64, ptr %t.54, align 8
  br label %b0.i37.join
b0.i37.join:
  %v22.1 = phi i64 [ %t.47, %b0.i37.ctor0 ], [ %t.53, %b0.i37.ctor1 ]
  %v22.2 = phi ptr [ %t.49, %b0.i37.ctor0 ], [ %t.51, %b0.i37.ctor1 ]
  call fastcc void @f.show_mixed(i64 noundef %v22.0, i64 noundef %v22.1, ptr noundef %v22.2, ptr noundef %v1)
  %t.55 = trunc i64 0 to i8
  store i8 %t.55, ptr %v1, align 1
  %t.56 = getelementptr i8, ptr %v1, i64 8
  store i64 1, ptr %t.56, align 8
  %t.57 = getelementptr i8, ptr %v1, i64 16
  store i64 poison, ptr %t.57, align 8
  %t.58 = load i8, ptr %v1, align 1
  %t.59 = freeze i8 %t.58
  %v25.0 = zext i8 %t.59 to i64
  %t.60 = getelementptr i8, ptr %v1, i64 8
  %t.61 = load i64, ptr %t.60, align 8
  %v25.1 = freeze i64 %t.61
  %t.62 = getelementptr i8, ptr %v1, i64 16
  %t.63 = load i64, ptr %t.62, align 8
  %v25.2 = freeze i64 %t.63
  call fastcc void @f.show_steps(i64 noundef %v25.0, i64 %v25.1, i64 %v25.2)
  %t.64 = trunc i64 1 to i8
  store i8 %t.64, ptr %v1, align 1
  %t.65 = getelementptr i8, ptr %v1, i64 8
  store i64 2, ptr %t.65, align 8
  %t.66 = getelementptr i8, ptr %v1, i64 16
  store i64 3, ptr %t.66, align 8
  %t.67 = load i8, ptr %v1, align 1
  %t.68 = freeze i8 %t.67
  %v29.0 = zext i8 %t.68 to i64
  %t.69 = getelementptr i8, ptr %v1, i64 8
  %t.70 = load i64, ptr %t.69, align 8
  %v29.1 = freeze i64 %t.70
  %t.71 = getelementptr i8, ptr %v1, i64 16
  %t.72 = load i64, ptr %t.71, align 8
  %v29.2 = freeze i64 %t.72
  call fastcc void @f.show_steps(i64 noundef %v29.0, i64 %v29.1, i64 %v29.2)
  %t.73 = trunc i64 2 to i8
  store i8 %t.73, ptr %v1, align 1
  %t.74 = getelementptr i8, ptr %v1, i64 8
  store i64 poison, ptr %t.74, align 8
  %t.75 = getelementptr i8, ptr %v1, i64 16
  store i64 poison, ptr %t.75, align 8
  %t.76 = load i8, ptr %v1, align 1
  %t.77 = freeze i8 %t.76
  %v31.0 = zext i8 %t.77 to i64
  %t.78 = getelementptr i8, ptr %v1, i64 8
  %t.79 = load i64, ptr %t.78, align 8
  %v31.1 = freeze i64 %t.79
  %t.80 = getelementptr i8, ptr %v1, i64 16
  %t.81 = load i64, ptr %t.80, align 8
  %v31.2 = freeze i64 %t.81
  call fastcc void @f.show_steps(i64 noundef %v31.0, i64 %v31.1, i64 %v31.2)
  switch i64 0, label %b0.i57.ctor0 [
    i64 1, label %b0.i57.ctor1
  ]
b0.i57.ctor0:
  %t.82 = trunc i64 0 to i8
  store i8 %t.82, ptr %v1, align 1
  %t.83 = getelementptr i8, ptr %v1, i64 8
  store i64 5, ptr %t.83, align 8
  br label %b0.i57.join
b0.i57.ctor1:
  store i8 -1, ptr %v1, align 1
  br label %b0.i57.join
b0.i57.join:
  %t.84 = load i8, ptr %v1, align 1
  %t.85 = icmp eq i8 %t.84, -1
  %t.86 = freeze i1 %t.85
  %v35.0 = select i1 %t.86, i64 1, i64 0
  switch i64 %v35.0, label %b0.i58.ctor0 [
    i64 1, label %b0.i58.ctor1
  ]
b0.i58.ctor0:
  %t.89 = load i8, ptr %v1, align 1
  %t.90 = freeze i8 %t.89
  %t.87 = zext i8 %t.90 to i64
  %t.91 = getelementptr i8, ptr %v1, i64 8
  %t.92 = load i64, ptr %t.91, align 8
  %t.88 = freeze i64 %t.92
  br label %b0.i58.join
b0.i58.ctor1:
  br label %b0.i58.join
b0.i58.join:
  %v35.1 = phi i64 [ %t.87, %b0.i58.ctor0 ], [ poison, %b0.i58.ctor1 ]
  %v35.2 = phi i64 [ %t.88, %b0.i58.ctor0 ], [ poison, %b0.i58.ctor1 ]
  call fastcc void @f.show_deep(i64 noundef %v35.0, i64 %v35.1, i64 %v35.2)
  switch i64 0, label %b0.i62.ctor0 [
    i64 1, label %b0.i62.ctor1
  ]
b0.i62.ctor0:
  %t.93 = trunc i64 1 to i8
  store i8 %t.93, ptr %v1, align 1
  %t.94 = getelementptr i8, ptr %v1, i64 8
  store i64 poison, ptr %t.94, align 8
  br label %b0.i62.join
b0.i62.ctor1:
  store i8 -1, ptr %v1, align 1
  br label %b0.i62.join
b0.i62.join:
  %t.95 = load i8, ptr %v1, align 1
  %t.96 = icmp eq i8 %t.95, -1
  %t.97 = freeze i1 %t.96
  %v38.0 = select i1 %t.97, i64 1, i64 0
  switch i64 %v38.0, label %b0.i63.ctor0 [
    i64 1, label %b0.i63.ctor1
  ]
b0.i63.ctor0:
  %t.100 = load i8, ptr %v1, align 1
  %t.101 = freeze i8 %t.100
  %t.98 = zext i8 %t.101 to i64
  %t.102 = getelementptr i8, ptr %v1, i64 8
  %t.103 = load i64, ptr %t.102, align 8
  %t.99 = freeze i64 %t.103
  br label %b0.i63.join
b0.i63.ctor1:
  br label %b0.i63.join
b0.i63.join:
  %v38.1 = phi i64 [ %t.98, %b0.i63.ctor0 ], [ poison, %b0.i63.ctor1 ]
  %v38.2 = phi i64 [ %t.99, %b0.i63.ctor0 ], [ poison, %b0.i63.ctor1 ]
  call fastcc void @f.show_deep(i64 noundef %v38.0, i64 %v38.1, i64 %v38.2)
  switch i64 1, label %b0.i66.ctor0 [
    i64 1, label %b0.i66.ctor1
  ]
b0.i66.ctor0:
  %t.104 = trunc i64 poison to i8
  store i8 %t.104, ptr %v1, align 1
  %t.105 = getelementptr i8, ptr %v1, i64 8
  store i64 poison, ptr %t.105, align 8
  br label %b0.i66.join
b0.i66.ctor1:
  store i8 -1, ptr %v1, align 1
  br label %b0.i66.join
b0.i66.join:
  %t.106 = load i8, ptr %v1, align 1
  %t.107 = icmp eq i8 %t.106, -1
  %t.108 = freeze i1 %t.107
  %v40.0 = select i1 %t.108, i64 1, i64 0
  switch i64 %v40.0, label %b0.i67.ctor0 [
    i64 1, label %b0.i67.ctor1
  ]
b0.i67.ctor0:
  %t.111 = load i8, ptr %v1, align 1
  %t.112 = freeze i8 %t.111
  %t.109 = zext i8 %t.112 to i64
  %t.113 = getelementptr i8, ptr %v1, i64 8
  %t.114 = load i64, ptr %t.113, align 8
  %t.110 = freeze i64 %t.114
  br label %b0.i67.join
b0.i67.ctor1:
  br label %b0.i67.join
b0.i67.join:
  %v40.1 = phi i64 [ %t.109, %b0.i67.ctor0 ], [ poison, %b0.i67.ctor1 ]
  %v40.2 = phi i64 [ %t.110, %b0.i67.ctor0 ], [ poison, %b0.i67.ctor1 ]
  call fastcc void @f.show_deep(i64 noundef %v40.0, i64 %v40.1, i64 %v40.2)
  call void @free(ptr noundef %v1)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
