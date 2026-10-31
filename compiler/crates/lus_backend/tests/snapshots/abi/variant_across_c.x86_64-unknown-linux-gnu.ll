; the LLVM IR of a Luminus program
target triple = "x86_64-unknown-linux-gnu"

@s.0 = private constant [5 x i8] c"here\00"
@s.1 = private constant [4 x i8] c"bad\00"
@s.2 = private constant [5 x i8] c"none\00"

declare i32 @putchar(i32 noundef)
declare i32 @puts(ptr noundef)
declare { i8, i64 } @lus_option(i8 noundef, i64 noundef)
declare i64 @lus_either_word(i8 noundef, i64 noundef)
declare { i8, i64 } @lus_either_make(i64 noundef, ptr noundef, i64 noundef)
declare void @lus_wide(ptr sret([3 x i64]) align 8, ptr noundef byval([3 x i64]) align 8)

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
  %t.14 = load i8, ptr %t.0, align 8
  %t.15 = freeze i8 %t.14
  %t.16 = getelementptr i8, ptr %t.0, i64 8
  %t.17 = load i64, ptr %t.16, align 8
  %t.18 = freeze i64 %t.17
  %t.19 = call { i8, i64 } @lus_option(i8 noundef %t.15, i64 noundef %t.18)
  %t.20 = extractvalue { i8, i64 } %t.19, 0
  %t.21 = freeze i8 %t.20
  store i8 %t.21, ptr %t.1, align 8
  %t.22 = extractvalue { i8, i64 } %t.19, 1
  %t.23 = freeze i64 %t.22
  %t.24 = getelementptr i8, ptr %t.1, i64 8
  store i64 %t.23, ptr %t.24, align 8
  %t.27 = load i8, ptr %t.1, align 1
  %t.28 = freeze i8 %t.27
  %t.25 = zext i8 %t.28 to i64
  %t.29 = getelementptr i8, ptr %t.1, i64 8
  %t.30 = load i64, ptr %t.29, align 8
  %t.26 = freeze i64 %t.30
  %v3.0 = freeze i64 %t.25
  %v3.1 = freeze i64 %t.26
  call fastcc void @f.show_option(i64 noundef %v3.0, i64 %v3.1)
  %t.31 = trunc i64 1 to i8
  store i8 %t.31, ptr %t.2, align 1
  %t.32 = getelementptr i8, ptr %t.2, i64 8
  store i64 poison, ptr %t.32, align 8
  %t.33 = load i8, ptr %t.2, align 8
  %t.34 = freeze i8 %t.33
  %t.35 = getelementptr i8, ptr %t.2, i64 8
  %t.36 = load i64, ptr %t.35, align 8
  %t.37 = freeze i64 %t.36
  %t.38 = call { i8, i64 } @lus_option(i8 noundef %t.34, i64 noundef %t.37)
  %t.39 = extractvalue { i8, i64 } %t.38, 0
  %t.40 = freeze i8 %t.39
  store i8 %t.40, ptr %t.3, align 8
  %t.41 = extractvalue { i8, i64 } %t.38, 1
  %t.42 = freeze i64 %t.41
  %t.43 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.42, ptr %t.43, align 8
  %t.46 = load i8, ptr %t.3, align 1
  %t.47 = freeze i8 %t.46
  %t.44 = zext i8 %t.47 to i64
  %t.48 = getelementptr i8, ptr %t.3, i64 8
  %t.49 = load i64, ptr %t.48, align 8
  %t.45 = freeze i64 %t.49
  %v5.0 = freeze i64 %t.44
  %v5.1 = freeze i64 %t.45
  call fastcc void @f.show_option(i64 noundef %v5.0, i64 %v5.1)
  %t.50 = trunc i64 0 to i8
  store i8 %t.50, ptr %t.4, align 1
  switch i64 0, label %b0.i10.a0.l0.ctor0 [
    i64 1, label %b0.i10.a0.l0.ctor1
  ]
b0.i10.a0.l0.ctor0:
  %t.51 = getelementptr i8, ptr %t.4, i64 8
  store i64 9, ptr %t.51, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.ctor1:
  %t.52 = getelementptr i8, ptr %t.4, i64 8
  store ptr poison, ptr %t.52, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.join:
  %t.53 = load i8, ptr %t.4, align 8
  %t.54 = freeze i8 %t.53
  %t.55 = getelementptr i8, ptr %t.4, i64 8
  %t.56 = load i64, ptr %t.55, align 8
  %t.57 = freeze i64 %t.56
  %t.58 = call i64 @lus_either_word(i8 noundef %t.54, i64 noundef %t.57)
  %v8 = freeze i64 %t.58
  br label %b0.i10.join
b0.i10.join:
  call fastcc void @f.print_line(i64 noundef %v8)
  %t.59 = trunc i64 1 to i8
  store i8 %t.59, ptr %t.5, align 1
  switch i64 1, label %b0.i13.a0.l0.ctor0 [
    i64 1, label %b0.i13.a0.l0.ctor1
  ]
b0.i13.a0.l0.ctor0:
  %t.60 = getelementptr i8, ptr %t.5, i64 8
  store i64 poison, ptr %t.60, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.ctor1:
  %t.61 = getelementptr i8, ptr %t.5, i64 8
  store ptr @s.0, ptr %t.61, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.join:
  %t.62 = load i8, ptr %t.5, align 8
  %t.63 = freeze i8 %t.62
  %t.64 = getelementptr i8, ptr %t.5, i64 8
  %t.65 = load i64, ptr %t.64, align 8
  %t.66 = freeze i64 %t.65
  %t.67 = call i64 @lus_either_word(i8 noundef %t.63, i64 noundef %t.66)
  %v10 = freeze i64 %t.67
  br label %b0.i13.join
b0.i13.join:
  call fastcc void @f.print_line(i64 noundef %v10)
  %t.68 = call { i8, i64 } @lus_either_make(i64 noundef 0, ptr noundef @s.0, i64 noundef 5)
  %t.69 = extractvalue { i8, i64 } %t.68, 0
  %t.70 = freeze i8 %t.69
  store i8 %t.70, ptr %t.6, align 8
  %t.71 = extractvalue { i8, i64 } %t.68, 1
  %t.72 = freeze i64 %t.71
  %t.73 = getelementptr i8, ptr %t.6, i64 8
  store i64 %t.72, ptr %t.73, align 8
  %t.77 = load i8, ptr %t.6, align 1
  %t.78 = freeze i8 %t.77
  %t.74 = zext i8 %t.78 to i64
  switch i64 %t.74, label %b0.i17.r0.ctor0 [
    i64 1, label %b0.i17.r0.ctor1
  ]
b0.i17.r0.ctor0:
  %t.80 = getelementptr i8, ptr %t.6, i64 8
  %t.79 = load i64, ptr %t.80, align 8
  br label %b0.i17.r0.join
b0.i17.r0.ctor1:
  %t.82 = getelementptr i8, ptr %t.6, i64 8
  %t.81 = load ptr, ptr %t.82, align 8
  br label %b0.i17.r0.join
b0.i17.r0.join:
  %t.75 = phi i64 [ %t.79, %b0.i17.r0.ctor0 ], [ poison, %b0.i17.r0.ctor1 ]
  %t.76 = phi ptr [ poison, %b0.i17.r0.ctor0 ], [ %t.81, %b0.i17.r0.ctor1 ]
  %v13.0 = freeze i64 %t.74
  %v13.1 = freeze i64 %t.75
  %v13.2 = freeze ptr %t.76
  br label %b0.i17.join
b0.i17.join:
  call fastcc void @f.show_either(i64 noundef %v13.0, i64 %v13.1, ptr %v13.2, ptr noundef @s.0)
  %t.83 = call { i8, i64 } @lus_either_make(i64 noundef 1, ptr noundef @s.0, i64 noundef 5)
  %t.84 = extractvalue { i8, i64 } %t.83, 0
  %t.85 = freeze i8 %t.84
  store i8 %t.85, ptr %t.7, align 8
  %t.86 = extractvalue { i8, i64 } %t.83, 1
  %t.87 = freeze i64 %t.86
  %t.88 = getelementptr i8, ptr %t.7, i64 8
  store i64 %t.87, ptr %t.88, align 8
  %t.92 = load i8, ptr %t.7, align 1
  %t.93 = freeze i8 %t.92
  %t.89 = zext i8 %t.93 to i64
  switch i64 %t.89, label %b0.i20.r0.ctor0 [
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
  %t.90 = phi i64 [ %t.94, %b0.i20.r0.ctor0 ], [ poison, %b0.i20.r0.ctor1 ]
  %t.91 = phi ptr [ poison, %b0.i20.r0.ctor0 ], [ %t.96, %b0.i20.r0.ctor1 ]
  %v15.0 = freeze i64 %t.89
  %v15.1 = freeze i64 %t.90
  %v15.2 = freeze ptr %t.91
  br label %b0.i20.join
b0.i20.join:
  call fastcc void @f.show_either(i64 noundef %v15.0, i64 %v15.1, ptr %v15.2, ptr noundef @s.0)
  %t.98 = trunc i64 0 to i8
  store i8 %t.98, ptr %t.8, align 1
  switch i64 0, label %b0.i24.a0.l0.ctor0 [
    i64 1, label %b0.i24.a0.l0.ctor1
  ]
b0.i24.a0.l0.ctor0:
  %t.99 = getelementptr i8, ptr %t.8, i64 8
  store i64 3, ptr %t.99, align 8
  %t.100 = getelementptr i8, ptr %t.8, i64 16
  store ptr @s.0, ptr %t.100, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.ctor1:
  %t.101 = getelementptr i8, ptr %t.8, i64 8
  store ptr @s.0, ptr %t.101, align 8
  %t.102 = getelementptr i8, ptr %t.8, i64 16
  store i64 3, ptr %t.102, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.9, ptr noundef byval([3 x i64]) align 8 %t.8)
  %t.106 = load i8, ptr %t.9, align 1
  %t.107 = freeze i8 %t.106
  %t.103 = zext i8 %t.107 to i64
  switch i64 %t.103, label %b0.i24.r0.ctor0 [
    i64 1, label %b0.i24.r0.ctor1
  ]
b0.i24.r0.ctor0:
  %t.109 = getelementptr i8, ptr %t.9, i64 8
  %t.108 = load i64, ptr %t.109, align 8
  %t.111 = getelementptr i8, ptr %t.9, i64 16
  %t.110 = load ptr, ptr %t.111, align 8
  br label %b0.i24.r0.join
b0.i24.r0.ctor1:
  %t.113 = getelementptr i8, ptr %t.9, i64 8
  %t.112 = load ptr, ptr %t.113, align 8
  %t.115 = getelementptr i8, ptr %t.9, i64 16
  %t.114 = load i64, ptr %t.115, align 8
  br label %b0.i24.r0.join
b0.i24.r0.join:
  %t.104 = phi i64 [ %t.108, %b0.i24.r0.ctor0 ], [ %t.114, %b0.i24.r0.ctor1 ]
  %t.105 = phi ptr [ %t.110, %b0.i24.r0.ctor0 ], [ %t.112, %b0.i24.r0.ctor1 ]
  %v18.0 = freeze i64 %t.103
  %v18.1 = freeze i64 %t.104
  %v18.2 = freeze ptr %t.105
  br label %b0.i24.join
b0.i24.join:
  call fastcc void @f.show_wide(i64 noundef %v18.0, i64 noundef %v18.1, ptr noundef %v18.2, ptr noundef @s.0)
  %t.116 = trunc i64 1 to i8
  store i8 %t.116, ptr %t.10, align 1
  switch i64 1, label %b0.i28.a0.l0.ctor0 [
    i64 1, label %b0.i28.a0.l0.ctor1
  ]
b0.i28.a0.l0.ctor0:
  %t.117 = getelementptr i8, ptr %t.10, i64 8
  store i64 4, ptr %t.117, align 8
  %t.118 = getelementptr i8, ptr %t.10, i64 16
  store ptr @s.0, ptr %t.118, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.ctor1:
  %t.119 = getelementptr i8, ptr %t.10, i64 8
  store ptr @s.0, ptr %t.119, align 8
  %t.120 = getelementptr i8, ptr %t.10, i64 16
  store i64 4, ptr %t.120, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.11, ptr noundef byval([3 x i64]) align 8 %t.10)
  %t.124 = load i8, ptr %t.11, align 1
  %t.125 = freeze i8 %t.124
  %t.121 = zext i8 %t.125 to i64
  switch i64 %t.121, label %b0.i28.r0.ctor0 [
    i64 1, label %b0.i28.r0.ctor1
  ]
b0.i28.r0.ctor0:
  %t.127 = getelementptr i8, ptr %t.11, i64 8
  %t.126 = load i64, ptr %t.127, align 8
  %t.129 = getelementptr i8, ptr %t.11, i64 16
  %t.128 = load ptr, ptr %t.129, align 8
  br label %b0.i28.r0.join
b0.i28.r0.ctor1:
  %t.131 = getelementptr i8, ptr %t.11, i64 8
  %t.130 = load ptr, ptr %t.131, align 8
  %t.133 = getelementptr i8, ptr %t.11, i64 16
  %t.132 = load i64, ptr %t.133, align 8
  br label %b0.i28.r0.join
b0.i28.r0.join:
  %t.122 = phi i64 [ %t.126, %b0.i28.r0.ctor0 ], [ %t.132, %b0.i28.r0.ctor1 ]
  %t.123 = phi ptr [ %t.128, %b0.i28.r0.ctor0 ], [ %t.130, %b0.i28.r0.ctor1 ]
  %v21.0 = freeze i64 %t.121
  %v21.1 = freeze i64 %t.122
  %v21.2 = freeze ptr %t.123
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
