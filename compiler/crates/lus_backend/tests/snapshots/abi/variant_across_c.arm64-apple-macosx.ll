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

; function show_either
define internal fastcc void @f.show_either(i64 noundef %v0.0, i64 %v0.1, ptr %v0.2, ptr noundef %v1) nounwind {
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
  %t.12 = trunc i64 0 to i8
  store i8 %t.12, ptr %t.0, align 1
  %t.13 = getelementptr i8, ptr %t.0, i64 8
  store i64 41, ptr %t.13, align 8
  %t.14 = load i64, ptr %t.0, align 8
  %t.15 = freeze i64 %t.14
  %t.16 = getelementptr i8, ptr %t.0, i64 8
  %t.17 = load i64, ptr %t.16, align 8
  %t.18 = freeze i64 %t.17
  %t.19 = insertvalue [2 x i64] poison, i64 %t.15, 0
  %t.20 = insertvalue [2 x i64] %t.19, i64 %t.18, 1
  %t.21 = call [2 x i64] @lus_option([2 x i64] noundef %t.20)
  %t.22 = extractvalue [2 x i64] %t.21, 0
  %t.23 = freeze i64 %t.22
  store i64 %t.23, ptr %t.1, align 8
  %t.24 = extractvalue [2 x i64] %t.21, 1
  %t.25 = freeze i64 %t.24
  %t.26 = getelementptr i8, ptr %t.1, i64 8
  store i64 %t.25, ptr %t.26, align 8
  %t.29 = load i8, ptr %t.1, align 1
  %t.30 = freeze i8 %t.29
  %t.27 = zext i8 %t.30 to i64
  %t.31 = getelementptr i8, ptr %t.1, i64 8
  %t.32 = load i64, ptr %t.31, align 8
  %t.28 = freeze i64 %t.32
  %v3.0 = freeze i64 %t.27
  %v3.1 = freeze i64 %t.28
  call fastcc void @f.show_option(i64 noundef %v3.0, i64 %v3.1)
  %t.33 = trunc i64 1 to i8
  store i8 %t.33, ptr %t.2, align 1
  %t.34 = getelementptr i8, ptr %t.2, i64 8
  store i64 poison, ptr %t.34, align 8
  %t.35 = load i64, ptr %t.2, align 8
  %t.36 = freeze i64 %t.35
  %t.37 = getelementptr i8, ptr %t.2, i64 8
  %t.38 = load i64, ptr %t.37, align 8
  %t.39 = freeze i64 %t.38
  %t.40 = insertvalue [2 x i64] poison, i64 %t.36, 0
  %t.41 = insertvalue [2 x i64] %t.40, i64 %t.39, 1
  %t.42 = call [2 x i64] @lus_option([2 x i64] noundef %t.41)
  %t.43 = extractvalue [2 x i64] %t.42, 0
  %t.44 = freeze i64 %t.43
  store i64 %t.44, ptr %t.3, align 8
  %t.45 = extractvalue [2 x i64] %t.42, 1
  %t.46 = freeze i64 %t.45
  %t.47 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.46, ptr %t.47, align 8
  %t.50 = load i8, ptr %t.3, align 1
  %t.51 = freeze i8 %t.50
  %t.48 = zext i8 %t.51 to i64
  %t.52 = getelementptr i8, ptr %t.3, i64 8
  %t.53 = load i64, ptr %t.52, align 8
  %t.49 = freeze i64 %t.53
  %v5.0 = freeze i64 %t.48
  %v5.1 = freeze i64 %t.49
  call fastcc void @f.show_option(i64 noundef %v5.0, i64 %v5.1)
  %t.54 = trunc i64 0 to i8
  store i8 %t.54, ptr %t.4, align 1
  switch i64 0, label %b0.i10.a0.l0.ctor0 [
    i64 1, label %b0.i10.a0.l0.ctor1
  ]
b0.i10.a0.l0.ctor0:
  %t.55 = getelementptr i8, ptr %t.4, i64 8
  store i64 9, ptr %t.55, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.ctor1:
  %t.56 = getelementptr i8, ptr %t.4, i64 8
  store ptr poison, ptr %t.56, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.join:
  %t.57 = load i64, ptr %t.4, align 8
  %t.58 = freeze i64 %t.57
  %t.59 = getelementptr i8, ptr %t.4, i64 8
  %t.60 = load i64, ptr %t.59, align 8
  %t.61 = freeze i64 %t.60
  %t.62 = insertvalue [2 x i64] poison, i64 %t.58, 0
  %t.63 = insertvalue [2 x i64] %t.62, i64 %t.61, 1
  %t.64 = call i64 @lus_either_word([2 x i64] noundef %t.63)
  %v8 = freeze i64 %t.64
  br label %b0.i10.join
b0.i10.join:
  call fastcc void @f.print_line(i64 noundef %v8)
  %t.65 = trunc i64 1 to i8
  store i8 %t.65, ptr %t.5, align 1
  switch i64 1, label %b0.i13.a0.l0.ctor0 [
    i64 1, label %b0.i13.a0.l0.ctor1
  ]
b0.i13.a0.l0.ctor0:
  %t.66 = getelementptr i8, ptr %t.5, i64 8
  store i64 poison, ptr %t.66, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.ctor1:
  %t.67 = getelementptr i8, ptr %t.5, i64 8
  store ptr @s.0, ptr %t.67, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.join:
  %t.68 = load i64, ptr %t.5, align 8
  %t.69 = freeze i64 %t.68
  %t.70 = getelementptr i8, ptr %t.5, i64 8
  %t.71 = load i64, ptr %t.70, align 8
  %t.72 = freeze i64 %t.71
  %t.73 = insertvalue [2 x i64] poison, i64 %t.69, 0
  %t.74 = insertvalue [2 x i64] %t.73, i64 %t.72, 1
  %t.75 = call i64 @lus_either_word([2 x i64] noundef %t.74)
  %v10 = freeze i64 %t.75
  br label %b0.i13.join
b0.i13.join:
  call fastcc void @f.print_line(i64 noundef %v10)
  %t.76 = call [2 x i64] @lus_either_make(i64 noundef 0, ptr noundef @s.0, i64 noundef 5)
  %t.77 = extractvalue [2 x i64] %t.76, 0
  %t.78 = freeze i64 %t.77
  store i64 %t.78, ptr %t.6, align 8
  %t.79 = extractvalue [2 x i64] %t.76, 1
  %t.80 = freeze i64 %t.79
  %t.81 = getelementptr i8, ptr %t.6, i64 8
  store i64 %t.80, ptr %t.81, align 8
  %t.85 = load i8, ptr %t.6, align 1
  %t.86 = freeze i8 %t.85
  %t.82 = zext i8 %t.86 to i64
  switch i64 %t.82, label %b0.i17.r0.ctor0 [
    i64 1, label %b0.i17.r0.ctor1
  ]
b0.i17.r0.ctor0:
  %t.88 = getelementptr i8, ptr %t.6, i64 8
  %t.87 = load i64, ptr %t.88, align 8
  br label %b0.i17.r0.join
b0.i17.r0.ctor1:
  %t.90 = getelementptr i8, ptr %t.6, i64 8
  %t.89 = load ptr, ptr %t.90, align 8
  br label %b0.i17.r0.join
b0.i17.r0.join:
  %t.83 = phi i64 [ %t.87, %b0.i17.r0.ctor0 ], [ poison, %b0.i17.r0.ctor1 ]
  %t.84 = phi ptr [ poison, %b0.i17.r0.ctor0 ], [ %t.89, %b0.i17.r0.ctor1 ]
  %v13.0 = freeze i64 %t.82
  %v13.1 = freeze i64 %t.83
  %v13.2 = freeze ptr %t.84
  br label %b0.i17.join
b0.i17.join:
  call fastcc void @f.show_either(i64 noundef %v13.0, i64 %v13.1, ptr %v13.2, ptr noundef @s.0)
  %t.91 = call [2 x i64] @lus_either_make(i64 noundef 1, ptr noundef @s.0, i64 noundef 5)
  %t.92 = extractvalue [2 x i64] %t.91, 0
  %t.93 = freeze i64 %t.92
  store i64 %t.93, ptr %t.7, align 8
  %t.94 = extractvalue [2 x i64] %t.91, 1
  %t.95 = freeze i64 %t.94
  %t.96 = getelementptr i8, ptr %t.7, i64 8
  store i64 %t.95, ptr %t.96, align 8
  %t.100 = load i8, ptr %t.7, align 1
  %t.101 = freeze i8 %t.100
  %t.97 = zext i8 %t.101 to i64
  switch i64 %t.97, label %b0.i20.r0.ctor0 [
    i64 1, label %b0.i20.r0.ctor1
  ]
b0.i20.r0.ctor0:
  %t.103 = getelementptr i8, ptr %t.7, i64 8
  %t.102 = load i64, ptr %t.103, align 8
  br label %b0.i20.r0.join
b0.i20.r0.ctor1:
  %t.105 = getelementptr i8, ptr %t.7, i64 8
  %t.104 = load ptr, ptr %t.105, align 8
  br label %b0.i20.r0.join
b0.i20.r0.join:
  %t.98 = phi i64 [ %t.102, %b0.i20.r0.ctor0 ], [ poison, %b0.i20.r0.ctor1 ]
  %t.99 = phi ptr [ poison, %b0.i20.r0.ctor0 ], [ %t.104, %b0.i20.r0.ctor1 ]
  %v15.0 = freeze i64 %t.97
  %v15.1 = freeze i64 %t.98
  %v15.2 = freeze ptr %t.99
  br label %b0.i20.join
b0.i20.join:
  call fastcc void @f.show_either(i64 noundef %v15.0, i64 %v15.1, ptr %v15.2, ptr noundef @s.0)
  %t.106 = trunc i64 0 to i8
  store i8 %t.106, ptr %t.8, align 1
  switch i64 0, label %b0.i24.a0.l0.ctor0 [
    i64 1, label %b0.i24.a0.l0.ctor1
  ]
b0.i24.a0.l0.ctor0:
  %t.107 = getelementptr i8, ptr %t.8, i64 8
  store i64 3, ptr %t.107, align 8
  %t.108 = getelementptr i8, ptr %t.8, i64 16
  store ptr @s.0, ptr %t.108, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.ctor1:
  %t.109 = getelementptr i8, ptr %t.8, i64 8
  store ptr @s.0, ptr %t.109, align 8
  %t.110 = getelementptr i8, ptr %t.8, i64 16
  store i64 3, ptr %t.110, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.9, ptr noundef %t.8)
  %t.114 = load i8, ptr %t.9, align 1
  %t.115 = freeze i8 %t.114
  %t.111 = zext i8 %t.115 to i64
  switch i64 %t.111, label %b0.i24.r0.ctor0 [
    i64 1, label %b0.i24.r0.ctor1
  ]
b0.i24.r0.ctor0:
  %t.117 = getelementptr i8, ptr %t.9, i64 8
  %t.116 = load i64, ptr %t.117, align 8
  %t.119 = getelementptr i8, ptr %t.9, i64 16
  %t.118 = load ptr, ptr %t.119, align 8
  br label %b0.i24.r0.join
b0.i24.r0.ctor1:
  %t.121 = getelementptr i8, ptr %t.9, i64 8
  %t.120 = load ptr, ptr %t.121, align 8
  %t.123 = getelementptr i8, ptr %t.9, i64 16
  %t.122 = load i64, ptr %t.123, align 8
  br label %b0.i24.r0.join
b0.i24.r0.join:
  %t.112 = phi i64 [ %t.116, %b0.i24.r0.ctor0 ], [ %t.122, %b0.i24.r0.ctor1 ]
  %t.113 = phi ptr [ %t.118, %b0.i24.r0.ctor0 ], [ %t.120, %b0.i24.r0.ctor1 ]
  %v18.0 = freeze i64 %t.111
  %v18.1 = freeze i64 %t.112
  %v18.2 = freeze ptr %t.113
  br label %b0.i24.join
b0.i24.join:
  call fastcc void @f.show_wide(i64 noundef %v18.0, i64 noundef %v18.1, ptr noundef %v18.2, ptr noundef @s.0)
  %t.124 = trunc i64 1 to i8
  store i8 %t.124, ptr %t.10, align 1
  switch i64 1, label %b0.i28.a0.l0.ctor0 [
    i64 1, label %b0.i28.a0.l0.ctor1
  ]
b0.i28.a0.l0.ctor0:
  %t.125 = getelementptr i8, ptr %t.10, i64 8
  store i64 4, ptr %t.125, align 8
  %t.126 = getelementptr i8, ptr %t.10, i64 16
  store ptr @s.0, ptr %t.126, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.ctor1:
  %t.127 = getelementptr i8, ptr %t.10, i64 8
  store ptr @s.0, ptr %t.127, align 8
  %t.128 = getelementptr i8, ptr %t.10, i64 16
  store i64 4, ptr %t.128, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.11, ptr noundef %t.10)
  %t.132 = load i8, ptr %t.11, align 1
  %t.133 = freeze i8 %t.132
  %t.129 = zext i8 %t.133 to i64
  switch i64 %t.129, label %b0.i28.r0.ctor0 [
    i64 1, label %b0.i28.r0.ctor1
  ]
b0.i28.r0.ctor0:
  %t.135 = getelementptr i8, ptr %t.11, i64 8
  %t.134 = load i64, ptr %t.135, align 8
  %t.137 = getelementptr i8, ptr %t.11, i64 16
  %t.136 = load ptr, ptr %t.137, align 8
  br label %b0.i28.r0.join
b0.i28.r0.ctor1:
  %t.139 = getelementptr i8, ptr %t.11, i64 8
  %t.138 = load ptr, ptr %t.139, align 8
  %t.141 = getelementptr i8, ptr %t.11, i64 16
  %t.140 = load i64, ptr %t.141, align 8
  br label %b0.i28.r0.join
b0.i28.r0.join:
  %t.130 = phi i64 [ %t.134, %b0.i28.r0.ctor0 ], [ %t.140, %b0.i28.r0.ctor1 ]
  %t.131 = phi ptr [ %t.136, %b0.i28.r0.ctor0 ], [ %t.138, %b0.i28.r0.ctor1 ]
  %v21.0 = freeze i64 %t.129
  %v21.1 = freeze i64 %t.130
  %v21.2 = freeze ptr %t.131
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
