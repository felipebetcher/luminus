; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"here\00"
@s.1 = private constant [4 x i8] c"bad\00"
@s.2 = private constant [5 x i8] c"none\00"

declare i32 @putchar(i32 noundef)
declare i32 @puts(ptr noundef)
declare [2 x i64] @lus_option([2 x i64] noundef)
declare i64 @lus_either_word([2 x i64] noundef)
declare [2 x i64] @lus_either_make(i64 noundef, ptr noundef, i64 noundef)
declare void @lus_wide(ptr sret([3 x i64]) align 8, ptr noundef)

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

; function show_option
define internal fastcc void @f.show_option(i64 noundef %v0.0, i64 noundef %v0.1) nounwind {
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

; function show_either
define internal fastcc void @f.show_either(i64 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2, ptr noundef %v1) nounwind {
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
  call fastcc void @f.print_line(i64 noundef %v2)
  ret void
b2:
  %v3 = phi ptr [ %v0.2, %b0.arm1 ]
  call fastcc void @f.same(ptr noundef %v3, ptr noundef %v1)
  ret void
}

; function show_wide
define internal fastcc void @f.show_wide(i64 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2, ptr noundef %v1) nounwind {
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
  call fastcc void @f.print_line(i64 noundef %v5)
  call fastcc void @f.same(ptr noundef %v4, ptr noundef %v1)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = alloca [2 x i64], align 8
  %t.1 = alloca [2 x i64], align 8
  %t.2 = alloca [2 x i64], align 8
  %t.3 = alloca [2 x i64], align 8
  %t.4 = alloca [2 x i64], align 8
  %t.5 = alloca [2 x i64], align 8
  %t.6 = alloca [2 x i64], align 8
  %t.7 = alloca [2 x i64], align 8
  %t.8 = alloca [3 x i64], align 8
  %t.9 = alloca [3 x i64], align 8
  %t.10 = alloca [3 x i64], align 8
  %t.11 = alloca [3 x i64], align 8
  store i64 0, ptr %t.0, align 8
  %t.12 = getelementptr i8, ptr %t.0, i64 8
  store i64 41, ptr %t.12, align 8
  %t.13 = load i64, ptr %t.0, align 8
  %t.14 = freeze i64 %t.13
  %t.15 = getelementptr i8, ptr %t.0, i64 8
  %t.16 = load i64, ptr %t.15, align 8
  %t.17 = freeze i64 %t.16
  %t.18 = insertvalue [2 x i64] poison, i64 %t.14, 0
  %t.19 = insertvalue [2 x i64] %t.18, i64 %t.17, 1
  %t.20 = call [2 x i64] @lus_option([2 x i64] noundef %t.19)
  %t.21 = extractvalue [2 x i64] %t.20, 0
  %t.22 = freeze i64 %t.21
  store i64 %t.22, ptr %t.1, align 8
  %t.23 = extractvalue [2 x i64] %t.20, 1
  %t.24 = freeze i64 %t.23
  %t.25 = getelementptr i8, ptr %t.1, i64 8
  store i64 %t.24, ptr %t.25, align 8
  %t.28 = load i64, ptr %t.1, align 8
  %t.26 = freeze i64 %t.28
  %t.29 = getelementptr i8, ptr %t.1, i64 8
  %t.30 = load i64, ptr %t.29, align 8
  %t.27 = freeze i64 %t.30
  %v3.0 = freeze i64 %t.26
  %v3.1 = freeze i64 %t.27
  call fastcc void @f.show_option(i64 noundef %v3.0, i64 noundef %v3.1)
  store i64 1, ptr %t.2, align 8
  %t.31 = getelementptr i8, ptr %t.2, i64 8
  store i64 0, ptr %t.31, align 8
  %t.32 = load i64, ptr %t.2, align 8
  %t.33 = freeze i64 %t.32
  %t.34 = getelementptr i8, ptr %t.2, i64 8
  %t.35 = load i64, ptr %t.34, align 8
  %t.36 = freeze i64 %t.35
  %t.37 = insertvalue [2 x i64] poison, i64 %t.33, 0
  %t.38 = insertvalue [2 x i64] %t.37, i64 %t.36, 1
  %t.39 = call [2 x i64] @lus_option([2 x i64] noundef %t.38)
  %t.40 = extractvalue [2 x i64] %t.39, 0
  %t.41 = freeze i64 %t.40
  store i64 %t.41, ptr %t.3, align 8
  %t.42 = extractvalue [2 x i64] %t.39, 1
  %t.43 = freeze i64 %t.42
  %t.44 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.43, ptr %t.44, align 8
  %t.47 = load i64, ptr %t.3, align 8
  %t.45 = freeze i64 %t.47
  %t.48 = getelementptr i8, ptr %t.3, i64 8
  %t.49 = load i64, ptr %t.48, align 8
  %t.46 = freeze i64 %t.49
  %v5.0 = freeze i64 %t.45
  %v5.1 = freeze i64 %t.46
  call fastcc void @f.show_option(i64 noundef %v5.0, i64 noundef %v5.1)
  store i64 0, ptr %t.4, align 8
  switch i64 0, label %b0.i10.a0.l0.ctor0 [
    i64 1, label %b0.i10.a0.l0.ctor1
  ]
b0.i10.a0.l0.ctor0:
  %t.50 = getelementptr i8, ptr %t.4, i64 8
  store i64 9, ptr %t.50, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.ctor1:
  %t.51 = getelementptr i8, ptr %t.4, i64 8
  store ptr null, ptr %t.51, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.join:
  %t.52 = load i64, ptr %t.4, align 8
  %t.53 = freeze i64 %t.52
  %t.54 = getelementptr i8, ptr %t.4, i64 8
  %t.55 = load i64, ptr %t.54, align 8
  %t.56 = freeze i64 %t.55
  %t.57 = insertvalue [2 x i64] poison, i64 %t.53, 0
  %t.58 = insertvalue [2 x i64] %t.57, i64 %t.56, 1
  %t.59 = call i64 @lus_either_word([2 x i64] noundef %t.58)
  %v8 = freeze i64 %t.59
  br label %b0.i10.join
b0.i10.join:
  call fastcc void @f.print_line(i64 noundef %v8)
  store i64 1, ptr %t.5, align 8
  switch i64 1, label %b0.i13.a0.l0.ctor0 [
    i64 1, label %b0.i13.a0.l0.ctor1
  ]
b0.i13.a0.l0.ctor0:
  %t.60 = getelementptr i8, ptr %t.5, i64 8
  store i64 0, ptr %t.60, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.ctor1:
  %t.61 = getelementptr i8, ptr %t.5, i64 8
  store ptr @s.0, ptr %t.61, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.join:
  %t.62 = load i64, ptr %t.5, align 8
  %t.63 = freeze i64 %t.62
  %t.64 = getelementptr i8, ptr %t.5, i64 8
  %t.65 = load i64, ptr %t.64, align 8
  %t.66 = freeze i64 %t.65
  %t.67 = insertvalue [2 x i64] poison, i64 %t.63, 0
  %t.68 = insertvalue [2 x i64] %t.67, i64 %t.66, 1
  %t.69 = call i64 @lus_either_word([2 x i64] noundef %t.68)
  %v10 = freeze i64 %t.69
  br label %b0.i13.join
b0.i13.join:
  call fastcc void @f.print_line(i64 noundef %v10)
  %t.70 = call [2 x i64] @lus_either_make(i64 noundef 0, ptr noundef @s.0, i64 noundef 5)
  %t.71 = extractvalue [2 x i64] %t.70, 0
  %t.72 = freeze i64 %t.71
  store i64 %t.72, ptr %t.6, align 8
  %t.73 = extractvalue [2 x i64] %t.70, 1
  %t.74 = freeze i64 %t.73
  %t.75 = getelementptr i8, ptr %t.6, i64 8
  store i64 %t.74, ptr %t.75, align 8
  %t.79 = load i64, ptr %t.6, align 8
  %t.76 = freeze i64 %t.79
  switch i64 %t.76, label %b0.i17.r0.ctor0 [
    i64 1, label %b0.i17.r0.ctor1
  ]
b0.i17.r0.ctor0:
  %t.81 = getelementptr i8, ptr %t.6, i64 8
  %t.80 = load i64, ptr %t.81, align 8
  br label %b0.i17.r0.join
b0.i17.r0.ctor1:
  %t.83 = getelementptr i8, ptr %t.6, i64 8
  %t.82 = load ptr, ptr %t.83, align 8
  br label %b0.i17.r0.join
b0.i17.r0.join:
  %t.77 = phi i64 [ %t.80, %b0.i17.r0.ctor0 ], [ 0, %b0.i17.r0.ctor1 ]
  %t.78 = phi ptr [ null, %b0.i17.r0.ctor0 ], [ %t.82, %b0.i17.r0.ctor1 ]
  %v13.0 = freeze i64 %t.76
  %v13.1 = freeze i64 %t.77
  %v13.2 = freeze ptr %t.78
  br label %b0.i17.join
b0.i17.join:
  call fastcc void @f.show_either(i64 noundef %v13.0, i64 noundef %v13.1, ptr noundef %v13.2, ptr noundef @s.0)
  %t.84 = call [2 x i64] @lus_either_make(i64 noundef 1, ptr noundef @s.0, i64 noundef 5)
  %t.85 = extractvalue [2 x i64] %t.84, 0
  %t.86 = freeze i64 %t.85
  store i64 %t.86, ptr %t.7, align 8
  %t.87 = extractvalue [2 x i64] %t.84, 1
  %t.88 = freeze i64 %t.87
  %t.89 = getelementptr i8, ptr %t.7, i64 8
  store i64 %t.88, ptr %t.89, align 8
  %t.93 = load i64, ptr %t.7, align 8
  %t.90 = freeze i64 %t.93
  switch i64 %t.90, label %b0.i20.r0.ctor0 [
    i64 1, label %b0.i20.r0.ctor1
  ]
b0.i20.r0.ctor0:
  %t.95 = getelementptr i8, ptr %t.7, i64 8
  %t.94 = load i64, ptr %t.95, align 8
  br label %b0.i20.r0.join
b0.i20.r0.ctor1:
  %t.97 = getelementptr i8, ptr %t.7, i64 8
  %t.96 = load ptr, ptr %t.97, align 8
  br label %b0.i20.r0.join
b0.i20.r0.join:
  %t.91 = phi i64 [ %t.94, %b0.i20.r0.ctor0 ], [ 0, %b0.i20.r0.ctor1 ]
  %t.92 = phi ptr [ null, %b0.i20.r0.ctor0 ], [ %t.96, %b0.i20.r0.ctor1 ]
  %v15.0 = freeze i64 %t.90
  %v15.1 = freeze i64 %t.91
  %v15.2 = freeze ptr %t.92
  br label %b0.i20.join
b0.i20.join:
  call fastcc void @f.show_either(i64 noundef %v15.0, i64 noundef %v15.1, ptr noundef %v15.2, ptr noundef @s.0)
  store i64 0, ptr %t.8, align 8
  switch i64 0, label %b0.i24.a0.l0.ctor0 [
    i64 1, label %b0.i24.a0.l0.ctor1
  ]
b0.i24.a0.l0.ctor0:
  %t.98 = getelementptr i8, ptr %t.8, i64 8
  store i64 3, ptr %t.98, align 8
  %t.99 = getelementptr i8, ptr %t.8, i64 16
  store ptr @s.0, ptr %t.99, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.ctor1:
  %t.100 = getelementptr i8, ptr %t.8, i64 8
  store ptr @s.0, ptr %t.100, align 8
  %t.101 = getelementptr i8, ptr %t.8, i64 16
  store i64 3, ptr %t.101, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.9, ptr noundef %t.8)
  %t.105 = load i64, ptr %t.9, align 8
  %t.102 = freeze i64 %t.105
  switch i64 %t.102, label %b0.i24.r0.ctor0 [
    i64 1, label %b0.i24.r0.ctor1
  ]
b0.i24.r0.ctor0:
  %t.107 = getelementptr i8, ptr %t.9, i64 8
  %t.106 = load i64, ptr %t.107, align 8
  %t.109 = getelementptr i8, ptr %t.9, i64 16
  %t.108 = load ptr, ptr %t.109, align 8
  br label %b0.i24.r0.join
b0.i24.r0.ctor1:
  %t.111 = getelementptr i8, ptr %t.9, i64 8
  %t.110 = load ptr, ptr %t.111, align 8
  %t.113 = getelementptr i8, ptr %t.9, i64 16
  %t.112 = load i64, ptr %t.113, align 8
  br label %b0.i24.r0.join
b0.i24.r0.join:
  %t.103 = phi i64 [ %t.106, %b0.i24.r0.ctor0 ], [ %t.112, %b0.i24.r0.ctor1 ]
  %t.104 = phi ptr [ %t.108, %b0.i24.r0.ctor0 ], [ %t.110, %b0.i24.r0.ctor1 ]
  %v18.0 = freeze i64 %t.102
  %v18.1 = freeze i64 %t.103
  %v18.2 = freeze ptr %t.104
  br label %b0.i24.join
b0.i24.join:
  call fastcc void @f.show_wide(i64 noundef %v18.0, i64 noundef %v18.1, ptr noundef %v18.2, ptr noundef @s.0)
  store i64 1, ptr %t.10, align 8
  switch i64 1, label %b0.i28.a0.l0.ctor0 [
    i64 1, label %b0.i28.a0.l0.ctor1
  ]
b0.i28.a0.l0.ctor0:
  %t.114 = getelementptr i8, ptr %t.10, i64 8
  store i64 4, ptr %t.114, align 8
  %t.115 = getelementptr i8, ptr %t.10, i64 16
  store ptr @s.0, ptr %t.115, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.ctor1:
  %t.116 = getelementptr i8, ptr %t.10, i64 8
  store ptr @s.0, ptr %t.116, align 8
  %t.117 = getelementptr i8, ptr %t.10, i64 16
  store i64 4, ptr %t.117, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.11, ptr noundef %t.10)
  %t.121 = load i64, ptr %t.11, align 8
  %t.118 = freeze i64 %t.121
  switch i64 %t.118, label %b0.i28.r0.ctor0 [
    i64 1, label %b0.i28.r0.ctor1
  ]
b0.i28.r0.ctor0:
  %t.123 = getelementptr i8, ptr %t.11, i64 8
  %t.122 = load i64, ptr %t.123, align 8
  %t.125 = getelementptr i8, ptr %t.11, i64 16
  %t.124 = load ptr, ptr %t.125, align 8
  br label %b0.i28.r0.join
b0.i28.r0.ctor1:
  %t.127 = getelementptr i8, ptr %t.11, i64 8
  %t.126 = load ptr, ptr %t.127, align 8
  %t.129 = getelementptr i8, ptr %t.11, i64 16
  %t.128 = load i64, ptr %t.129, align 8
  br label %b0.i28.r0.join
b0.i28.r0.join:
  %t.119 = phi i64 [ %t.122, %b0.i28.r0.ctor0 ], [ %t.128, %b0.i28.r0.ctor1 ]
  %t.120 = phi ptr [ %t.124, %b0.i28.r0.ctor0 ], [ %t.126, %b0.i28.r0.ctor1 ]
  %v21.0 = freeze i64 %t.118
  %v21.1 = freeze i64 %t.119
  %v21.2 = freeze ptr %t.120
  br label %b0.i28.join
b0.i28.join:
  call fastcc void @f.show_wide(i64 noundef %v21.0, i64 noundef %v21.1, ptr noundef %v21.2, ptr noundef @s.0)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
