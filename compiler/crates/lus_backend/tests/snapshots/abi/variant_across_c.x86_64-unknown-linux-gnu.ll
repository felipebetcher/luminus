; the LLVM IR of a Luminus program
target triple = "x86_64-unknown-linux-gnu"

@s.0 = private constant [5 x i8] c"here\00"
@s.1 = private constant [4 x i8] c"bad\00"
@s.2 = private constant [5 x i8] c"none\00"

declare i32 @putchar(i32 noundef)
declare i32 @puts(ptr noundef)
declare { i64, i64 } @lus_option(i64 noundef, i64 noundef)
declare i64 @lus_either_word(i64 noundef, i64 noundef)
declare { i64, i64 } @lus_either_make(i64 noundef, ptr noundef, i64 noundef)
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
  %t.18 = call { i64, i64 } @lus_option(i64 noundef %t.14, i64 noundef %t.17)
  %t.19 = extractvalue { i64, i64 } %t.18, 0
  %t.20 = freeze i64 %t.19
  store i64 %t.20, ptr %t.1, align 8
  %t.21 = extractvalue { i64, i64 } %t.18, 1
  %t.22 = freeze i64 %t.21
  %t.23 = getelementptr i8, ptr %t.1, i64 8
  store i64 %t.22, ptr %t.23, align 8
  %t.26 = load i64, ptr %t.1, align 8
  %t.24 = freeze i64 %t.26
  %t.27 = getelementptr i8, ptr %t.1, i64 8
  %t.28 = load i64, ptr %t.27, align 8
  %t.25 = freeze i64 %t.28
  %v3.0 = freeze i64 %t.24
  %v3.1 = freeze i64 %t.25
  call fastcc void @f.show_option(i64 noundef %v3.0, i64 noundef %v3.1)
  store i64 1, ptr %t.2, align 8
  %t.29 = getelementptr i8, ptr %t.2, i64 8
  store i64 0, ptr %t.29, align 8
  %t.30 = load i64, ptr %t.2, align 8
  %t.31 = freeze i64 %t.30
  %t.32 = getelementptr i8, ptr %t.2, i64 8
  %t.33 = load i64, ptr %t.32, align 8
  %t.34 = freeze i64 %t.33
  %t.35 = call { i64, i64 } @lus_option(i64 noundef %t.31, i64 noundef %t.34)
  %t.36 = extractvalue { i64, i64 } %t.35, 0
  %t.37 = freeze i64 %t.36
  store i64 %t.37, ptr %t.3, align 8
  %t.38 = extractvalue { i64, i64 } %t.35, 1
  %t.39 = freeze i64 %t.38
  %t.40 = getelementptr i8, ptr %t.3, i64 8
  store i64 %t.39, ptr %t.40, align 8
  %t.43 = load i64, ptr %t.3, align 8
  %t.41 = freeze i64 %t.43
  %t.44 = getelementptr i8, ptr %t.3, i64 8
  %t.45 = load i64, ptr %t.44, align 8
  %t.42 = freeze i64 %t.45
  %v5.0 = freeze i64 %t.41
  %v5.1 = freeze i64 %t.42
  call fastcc void @f.show_option(i64 noundef %v5.0, i64 noundef %v5.1)
  store i64 0, ptr %t.4, align 8
  switch i64 0, label %b0.i10.a0.l0.ctor0 [
    i64 1, label %b0.i10.a0.l0.ctor1
  ]
b0.i10.a0.l0.ctor0:
  %t.46 = getelementptr i8, ptr %t.4, i64 8
  store i64 9, ptr %t.46, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.ctor1:
  %t.47 = getelementptr i8, ptr %t.4, i64 8
  store ptr null, ptr %t.47, align 8
  br label %b0.i10.a0.l0.join
b0.i10.a0.l0.join:
  %t.48 = load i64, ptr %t.4, align 8
  %t.49 = freeze i64 %t.48
  %t.50 = getelementptr i8, ptr %t.4, i64 8
  %t.51 = load i64, ptr %t.50, align 8
  %t.52 = freeze i64 %t.51
  %t.53 = call i64 @lus_either_word(i64 noundef %t.49, i64 noundef %t.52)
  %v8 = freeze i64 %t.53
  br label %b0.i10.join
b0.i10.join:
  call fastcc void @f.print_line(i64 noundef %v8)
  store i64 1, ptr %t.5, align 8
  switch i64 1, label %b0.i13.a0.l0.ctor0 [
    i64 1, label %b0.i13.a0.l0.ctor1
  ]
b0.i13.a0.l0.ctor0:
  %t.54 = getelementptr i8, ptr %t.5, i64 8
  store i64 0, ptr %t.54, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.ctor1:
  %t.55 = getelementptr i8, ptr %t.5, i64 8
  store ptr @s.0, ptr %t.55, align 8
  br label %b0.i13.a0.l0.join
b0.i13.a0.l0.join:
  %t.56 = load i64, ptr %t.5, align 8
  %t.57 = freeze i64 %t.56
  %t.58 = getelementptr i8, ptr %t.5, i64 8
  %t.59 = load i64, ptr %t.58, align 8
  %t.60 = freeze i64 %t.59
  %t.61 = call i64 @lus_either_word(i64 noundef %t.57, i64 noundef %t.60)
  %v10 = freeze i64 %t.61
  br label %b0.i13.join
b0.i13.join:
  call fastcc void @f.print_line(i64 noundef %v10)
  %t.62 = call { i64, i64 } @lus_either_make(i64 noundef 0, ptr noundef @s.0, i64 noundef 5)
  %t.63 = extractvalue { i64, i64 } %t.62, 0
  %t.64 = freeze i64 %t.63
  store i64 %t.64, ptr %t.6, align 8
  %t.65 = extractvalue { i64, i64 } %t.62, 1
  %t.66 = freeze i64 %t.65
  %t.67 = getelementptr i8, ptr %t.6, i64 8
  store i64 %t.66, ptr %t.67, align 8
  %t.71 = load i64, ptr %t.6, align 8
  %t.68 = freeze i64 %t.71
  switch i64 %t.68, label %b0.i17.r0.ctor0 [
    i64 1, label %b0.i17.r0.ctor1
  ]
b0.i17.r0.ctor0:
  %t.73 = getelementptr i8, ptr %t.6, i64 8
  %t.72 = load i64, ptr %t.73, align 8
  br label %b0.i17.r0.join
b0.i17.r0.ctor1:
  %t.75 = getelementptr i8, ptr %t.6, i64 8
  %t.74 = load ptr, ptr %t.75, align 8
  br label %b0.i17.r0.join
b0.i17.r0.join:
  %t.69 = phi i64 [ %t.72, %b0.i17.r0.ctor0 ], [ 0, %b0.i17.r0.ctor1 ]
  %t.70 = phi ptr [ null, %b0.i17.r0.ctor0 ], [ %t.74, %b0.i17.r0.ctor1 ]
  %v13.0 = freeze i64 %t.68
  %v13.1 = freeze i64 %t.69
  %v13.2 = freeze ptr %t.70
  br label %b0.i17.join
b0.i17.join:
  call fastcc void @f.show_either(i64 noundef %v13.0, i64 noundef %v13.1, ptr noundef %v13.2, ptr noundef @s.0)
  %t.76 = call { i64, i64 } @lus_either_make(i64 noundef 1, ptr noundef @s.0, i64 noundef 5)
  %t.77 = extractvalue { i64, i64 } %t.76, 0
  %t.78 = freeze i64 %t.77
  store i64 %t.78, ptr %t.7, align 8
  %t.79 = extractvalue { i64, i64 } %t.76, 1
  %t.80 = freeze i64 %t.79
  %t.81 = getelementptr i8, ptr %t.7, i64 8
  store i64 %t.80, ptr %t.81, align 8
  %t.85 = load i64, ptr %t.7, align 8
  %t.82 = freeze i64 %t.85
  switch i64 %t.82, label %b0.i20.r0.ctor0 [
    i64 1, label %b0.i20.r0.ctor1
  ]
b0.i20.r0.ctor0:
  %t.87 = getelementptr i8, ptr %t.7, i64 8
  %t.86 = load i64, ptr %t.87, align 8
  br label %b0.i20.r0.join
b0.i20.r0.ctor1:
  %t.89 = getelementptr i8, ptr %t.7, i64 8
  %t.88 = load ptr, ptr %t.89, align 8
  br label %b0.i20.r0.join
b0.i20.r0.join:
  %t.83 = phi i64 [ %t.86, %b0.i20.r0.ctor0 ], [ 0, %b0.i20.r0.ctor1 ]
  %t.84 = phi ptr [ null, %b0.i20.r0.ctor0 ], [ %t.88, %b0.i20.r0.ctor1 ]
  %v15.0 = freeze i64 %t.82
  %v15.1 = freeze i64 %t.83
  %v15.2 = freeze ptr %t.84
  br label %b0.i20.join
b0.i20.join:
  call fastcc void @f.show_either(i64 noundef %v15.0, i64 noundef %v15.1, ptr noundef %v15.2, ptr noundef @s.0)
  store i64 0, ptr %t.8, align 8
  switch i64 0, label %b0.i24.a0.l0.ctor0 [
    i64 1, label %b0.i24.a0.l0.ctor1
  ]
b0.i24.a0.l0.ctor0:
  %t.90 = getelementptr i8, ptr %t.8, i64 8
  store i64 3, ptr %t.90, align 8
  %t.91 = getelementptr i8, ptr %t.8, i64 16
  store ptr @s.0, ptr %t.91, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.ctor1:
  %t.92 = getelementptr i8, ptr %t.8, i64 8
  store ptr @s.0, ptr %t.92, align 8
  %t.93 = getelementptr i8, ptr %t.8, i64 16
  store i64 3, ptr %t.93, align 8
  br label %b0.i24.a0.l0.join
b0.i24.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.9, ptr noundef byval([3 x i64]) align 8 %t.8)
  %t.97 = load i64, ptr %t.9, align 8
  %t.94 = freeze i64 %t.97
  switch i64 %t.94, label %b0.i24.r0.ctor0 [
    i64 1, label %b0.i24.r0.ctor1
  ]
b0.i24.r0.ctor0:
  %t.99 = getelementptr i8, ptr %t.9, i64 8
  %t.98 = load i64, ptr %t.99, align 8
  %t.101 = getelementptr i8, ptr %t.9, i64 16
  %t.100 = load ptr, ptr %t.101, align 8
  br label %b0.i24.r0.join
b0.i24.r0.ctor1:
  %t.103 = getelementptr i8, ptr %t.9, i64 8
  %t.102 = load ptr, ptr %t.103, align 8
  %t.105 = getelementptr i8, ptr %t.9, i64 16
  %t.104 = load i64, ptr %t.105, align 8
  br label %b0.i24.r0.join
b0.i24.r0.join:
  %t.95 = phi i64 [ %t.98, %b0.i24.r0.ctor0 ], [ %t.104, %b0.i24.r0.ctor1 ]
  %t.96 = phi ptr [ %t.100, %b0.i24.r0.ctor0 ], [ %t.102, %b0.i24.r0.ctor1 ]
  %v18.0 = freeze i64 %t.94
  %v18.1 = freeze i64 %t.95
  %v18.2 = freeze ptr %t.96
  br label %b0.i24.join
b0.i24.join:
  call fastcc void @f.show_wide(i64 noundef %v18.0, i64 noundef %v18.1, ptr noundef %v18.2, ptr noundef @s.0)
  store i64 1, ptr %t.10, align 8
  switch i64 1, label %b0.i28.a0.l0.ctor0 [
    i64 1, label %b0.i28.a0.l0.ctor1
  ]
b0.i28.a0.l0.ctor0:
  %t.106 = getelementptr i8, ptr %t.10, i64 8
  store i64 4, ptr %t.106, align 8
  %t.107 = getelementptr i8, ptr %t.10, i64 16
  store ptr @s.0, ptr %t.107, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.ctor1:
  %t.108 = getelementptr i8, ptr %t.10, i64 8
  store ptr @s.0, ptr %t.108, align 8
  %t.109 = getelementptr i8, ptr %t.10, i64 16
  store i64 4, ptr %t.109, align 8
  br label %b0.i28.a0.l0.join
b0.i28.a0.l0.join:
  call void @lus_wide(ptr sret([3 x i64]) align 8 %t.11, ptr noundef byval([3 x i64]) align 8 %t.10)
  %t.113 = load i64, ptr %t.11, align 8
  %t.110 = freeze i64 %t.113
  switch i64 %t.110, label %b0.i28.r0.ctor0 [
    i64 1, label %b0.i28.r0.ctor1
  ]
b0.i28.r0.ctor0:
  %t.115 = getelementptr i8, ptr %t.11, i64 8
  %t.114 = load i64, ptr %t.115, align 8
  %t.117 = getelementptr i8, ptr %t.11, i64 16
  %t.116 = load ptr, ptr %t.117, align 8
  br label %b0.i28.r0.join
b0.i28.r0.ctor1:
  %t.119 = getelementptr i8, ptr %t.11, i64 8
  %t.118 = load ptr, ptr %t.119, align 8
  %t.121 = getelementptr i8, ptr %t.11, i64 16
  %t.120 = load i64, ptr %t.121, align 8
  br label %b0.i28.r0.join
b0.i28.r0.join:
  %t.111 = phi i64 [ %t.114, %b0.i28.r0.ctor0 ], [ %t.120, %b0.i28.r0.ctor1 ]
  %t.112 = phi ptr [ %t.116, %b0.i28.r0.ctor0 ], [ %t.118, %b0.i28.r0.ctor1 ]
  %v21.0 = freeze i64 %t.110
  %v21.1 = freeze i64 %t.111
  %v21.2 = freeze ptr %t.112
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
