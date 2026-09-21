; the LLVM IR of a Luminus program (m5.md B2)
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
define internal fastcc void @f.show_option(i1 noundef %v0.0, i64 noundef %v0.1) nounwind {
b0:
  br i1 %v0.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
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
define internal fastcc void @f.show_ptr(i1 noundef %v0.0, ptr noundef %v0.1, ptr noundef %v1) nounwind {
b0:
  br i1 %v0.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
b1:
  %v2 = phi ptr [ %v0.1, %b0.arm0 ]
  call fastcc void @f.same(ptr noundef %v2, ptr noundef %v1)
  ret void
b2:
  %t.0 = call i32 @puts(ptr noundef @s.2)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
}

; function show_sides
define internal fastcc void @f.show_sides(i1 noundef %v0.0, i64 noundef %v0.1) nounwind {
b0:
  br i1 %v0.0, label %b0.arm1, label %b0.arm0
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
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
define internal fastcc void @f.show_mixed(i1 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2, ptr noundef %v1) nounwind {
b0:
  br i1 %v0.0, label %b0.arm1, label %b0.arm0
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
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
define internal fastcc void @f.show_steps(i64 noundef %v0.0, i64 noundef %v0.1, i64 noundef %v0.2) nounwind {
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
define internal fastcc void @f.show_deep(i1 noundef %v0.0, i1 noundef %v0.1, i64 noundef %v0.2) nounwind {
b0:
  br i1 %v0.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
b1:
  %v1.0 = phi i1 [ %v0.1, %b0.arm0 ]
  %v1.1 = phi i64 [ %v0.2, %b0.arm0 ]
  call fastcc void @f.show_option(i1 noundef %v1.0, i64 noundef %v1.1)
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
  %t.1 = zext i1 false to i64
  store i64 %t.1, ptr %v1
  %t.2 = getelementptr i8, ptr %v1, i64 8
  store i64 42, ptr %t.2
  %t.3 = load i64, ptr %v1
  %t.4 = freeze i64 %t.3
  %v4.0 = trunc i64 %t.4 to i1
  %t.5 = getelementptr i8, ptr %v1, i64 8
  %t.6 = load i64, ptr %t.5
  %v4.1 = freeze i64 %t.6
  call fastcc void @f.show_option(i1 noundef %v4.0, i64 noundef %v4.1)
  %t.7 = zext i1 true to i64
  store i64 %t.7, ptr %v1
  %t.8 = getelementptr i8, ptr %v1, i64 8
  store i64 0, ptr %t.8
  %t.9 = load i64, ptr %v1
  %t.10 = freeze i64 %t.9
  %v6.0 = trunc i64 %t.10 to i1
  %t.11 = getelementptr i8, ptr %v1, i64 8
  %t.12 = load i64, ptr %t.11
  %v6.1 = freeze i64 %t.12
  call fastcc void @f.show_option(i1 noundef %v6.0, i64 noundef %v6.1)
  %t.13 = zext i1 false to i64
  store i64 %t.13, ptr %v1
  %t.14 = getelementptr i8, ptr %v1, i64 8
  store ptr %v1, ptr %t.14
  %t.15 = load i64, ptr %v1
  %t.16 = freeze i64 %t.15
  %v8.0 = trunc i64 %t.16 to i1
  %t.17 = getelementptr i8, ptr %v1, i64 8
  %t.18 = load ptr, ptr %t.17
  %v8.1 = freeze ptr %t.18
  call fastcc void @f.show_ptr(i1 noundef %v8.0, ptr noundef %v8.1, ptr noundef %v1)
  %t.19 = zext i1 true to i64
  store i64 %t.19, ptr %v1
  %t.20 = getelementptr i8, ptr %v1, i64 8
  store ptr null, ptr %t.20
  %t.21 = load i64, ptr %v1
  %t.22 = freeze i64 %t.21
  %v10.0 = trunc i64 %t.22 to i1
  %t.23 = getelementptr i8, ptr %v1, i64 8
  %t.24 = load ptr, ptr %t.23
  %v10.1 = freeze ptr %t.24
  call fastcc void @f.show_ptr(i1 noundef %v10.0, ptr noundef %v10.1, ptr noundef %v1)
  %t.25 = zext i1 false to i64
  store i64 %t.25, ptr %v1
  %t.26 = getelementptr i8, ptr %v1, i64 8
  store i64 7, ptr %t.26
  %t.27 = load i64, ptr %v1
  %t.28 = freeze i64 %t.27
  %v13.0 = trunc i64 %t.28 to i1
  %t.29 = getelementptr i8, ptr %v1, i64 8
  %t.30 = load i64, ptr %t.29
  %v13.1 = freeze i64 %t.30
  call fastcc void @f.show_sides(i1 noundef %v13.0, i64 noundef %v13.1)
  %t.31 = zext i1 true to i64
  store i64 %t.31, ptr %v1
  %t.32 = getelementptr i8, ptr %v1, i64 8
  store i64 8, ptr %t.32
  %t.33 = load i64, ptr %v1
  %t.34 = freeze i64 %t.33
  %v16.0 = trunc i64 %t.34 to i1
  %t.35 = getelementptr i8, ptr %v1, i64 8
  %t.36 = load i64, ptr %t.35
  %v16.1 = freeze i64 %t.36
  call fastcc void @f.show_sides(i1 noundef %v16.0, i64 noundef %v16.1)
  %t.37 = zext i1 false to i64
  store i64 %t.37, ptr %v1
  br i1 false, label %b0.i31.ctor1, label %b0.i31.ctor0
b0.i31.ctor0:
  %t.38 = getelementptr i8, ptr %v1, i64 8
  store i64 9, ptr %t.38
  %t.39 = getelementptr i8, ptr %v1, i64 16
  store ptr %v1, ptr %t.39
  br label %b0.i31.join
b0.i31.ctor1:
  %t.40 = getelementptr i8, ptr %v1, i64 8
  store ptr %v1, ptr %t.40
  %t.41 = getelementptr i8, ptr %v1, i64 16
  store i64 9, ptr %t.41
  br label %b0.i31.join
b0.i31.join:
  %t.42 = load i64, ptr %v1
  %t.43 = freeze i64 %t.42
  %v19.0 = trunc i64 %t.43 to i1
  br i1 %v19.0, label %b0.i32.ctor1, label %b0.i32.ctor0
b0.i32.ctor0:
  %t.45 = getelementptr i8, ptr %v1, i64 8
  %t.44 = load i64, ptr %t.45
  %t.47 = getelementptr i8, ptr %v1, i64 16
  %t.46 = load ptr, ptr %t.47
  br label %b0.i32.join
b0.i32.ctor1:
  %t.49 = getelementptr i8, ptr %v1, i64 8
  %t.48 = load ptr, ptr %t.49
  %t.51 = getelementptr i8, ptr %v1, i64 16
  %t.50 = load i64, ptr %t.51
  br label %b0.i32.join
b0.i32.join:
  %v19.1 = phi i64 [ %t.44, %b0.i32.ctor0 ], [ %t.50, %b0.i32.ctor1 ]
  %v19.2 = phi ptr [ %t.46, %b0.i32.ctor0 ], [ %t.48, %b0.i32.ctor1 ]
  call fastcc void @f.show_mixed(i1 noundef %v19.0, i64 noundef %v19.1, ptr noundef %v19.2, ptr noundef %v1)
  %t.52 = zext i1 true to i64
  store i64 %t.52, ptr %v1
  br i1 true, label %b0.i36.ctor1, label %b0.i36.ctor0
b0.i36.ctor0:
  %t.53 = getelementptr i8, ptr %v1, i64 8
  store i64 10, ptr %t.53
  %t.54 = getelementptr i8, ptr %v1, i64 16
  store ptr %v1, ptr %t.54
  br label %b0.i36.join
b0.i36.ctor1:
  %t.55 = getelementptr i8, ptr %v1, i64 8
  store ptr %v1, ptr %t.55
  %t.56 = getelementptr i8, ptr %v1, i64 16
  store i64 10, ptr %t.56
  br label %b0.i36.join
b0.i36.join:
  %t.57 = load i64, ptr %v1
  %t.58 = freeze i64 %t.57
  %v22.0 = trunc i64 %t.58 to i1
  br i1 %v22.0, label %b0.i37.ctor1, label %b0.i37.ctor0
b0.i37.ctor0:
  %t.60 = getelementptr i8, ptr %v1, i64 8
  %t.59 = load i64, ptr %t.60
  %t.62 = getelementptr i8, ptr %v1, i64 16
  %t.61 = load ptr, ptr %t.62
  br label %b0.i37.join
b0.i37.ctor1:
  %t.64 = getelementptr i8, ptr %v1, i64 8
  %t.63 = load ptr, ptr %t.64
  %t.66 = getelementptr i8, ptr %v1, i64 16
  %t.65 = load i64, ptr %t.66
  br label %b0.i37.join
b0.i37.join:
  %v22.1 = phi i64 [ %t.59, %b0.i37.ctor0 ], [ %t.65, %b0.i37.ctor1 ]
  %v22.2 = phi ptr [ %t.61, %b0.i37.ctor0 ], [ %t.63, %b0.i37.ctor1 ]
  call fastcc void @f.show_mixed(i1 noundef %v22.0, i64 noundef %v22.1, ptr noundef %v22.2, ptr noundef %v1)
  store i64 0, ptr %v1
  %t.67 = getelementptr i8, ptr %v1, i64 8
  store i64 1, ptr %t.67
  %t.68 = getelementptr i8, ptr %v1, i64 16
  store i64 0, ptr %t.68
  %t.69 = load i64, ptr %v1
  %v25.0 = freeze i64 %t.69
  %t.70 = getelementptr i8, ptr %v1, i64 8
  %t.71 = load i64, ptr %t.70
  %v25.1 = freeze i64 %t.71
  %t.72 = getelementptr i8, ptr %v1, i64 16
  %t.73 = load i64, ptr %t.72
  %v25.2 = freeze i64 %t.73
  call fastcc void @f.show_steps(i64 noundef %v25.0, i64 noundef %v25.1, i64 noundef %v25.2)
  store i64 1, ptr %v1
  %t.74 = getelementptr i8, ptr %v1, i64 8
  store i64 2, ptr %t.74
  %t.75 = getelementptr i8, ptr %v1, i64 16
  store i64 3, ptr %t.75
  %t.76 = load i64, ptr %v1
  %v29.0 = freeze i64 %t.76
  %t.77 = getelementptr i8, ptr %v1, i64 8
  %t.78 = load i64, ptr %t.77
  %v29.1 = freeze i64 %t.78
  %t.79 = getelementptr i8, ptr %v1, i64 16
  %t.80 = load i64, ptr %t.79
  %v29.2 = freeze i64 %t.80
  call fastcc void @f.show_steps(i64 noundef %v29.0, i64 noundef %v29.1, i64 noundef %v29.2)
  store i64 2, ptr %v1
  %t.81 = getelementptr i8, ptr %v1, i64 8
  store i64 0, ptr %t.81
  %t.82 = getelementptr i8, ptr %v1, i64 16
  store i64 0, ptr %t.82
  %t.83 = load i64, ptr %v1
  %v31.0 = freeze i64 %t.83
  %t.84 = getelementptr i8, ptr %v1, i64 8
  %t.85 = load i64, ptr %t.84
  %v31.1 = freeze i64 %t.85
  %t.86 = getelementptr i8, ptr %v1, i64 16
  %t.87 = load i64, ptr %t.86
  %v31.2 = freeze i64 %t.87
  call fastcc void @f.show_steps(i64 noundef %v31.0, i64 noundef %v31.1, i64 noundef %v31.2)
  %t.88 = zext i1 false to i64
  store i64 %t.88, ptr %v1
  br i1 false, label %b0.i57.ctor1, label %b0.i57.ctor0
b0.i57.ctor0:
  %t.89 = zext i1 false to i64
  %t.90 = getelementptr i8, ptr %v1, i64 8
  store i64 %t.89, ptr %t.90
  %t.91 = getelementptr i8, ptr %v1, i64 16
  store i64 5, ptr %t.91
  br label %b0.i57.join
b0.i57.ctor1:
  br label %b0.i57.join
b0.i57.join:
  %t.92 = load i64, ptr %v1
  %t.93 = freeze i64 %t.92
  %v35.0 = trunc i64 %t.93 to i1
  br i1 %v35.0, label %b0.i58.ctor1, label %b0.i58.ctor0
b0.i58.ctor0:
  %t.96 = getelementptr i8, ptr %v1, i64 8
  %t.97 = load i64, ptr %t.96
  %t.98 = freeze i64 %t.97
  %t.94 = trunc i64 %t.98 to i1
  %t.99 = getelementptr i8, ptr %v1, i64 16
  %t.100 = load i64, ptr %t.99
  %t.95 = freeze i64 %t.100
  br label %b0.i58.join
b0.i58.ctor1:
  br label %b0.i58.join
b0.i58.join:
  %v35.1 = phi i1 [ %t.94, %b0.i58.ctor0 ], [ false, %b0.i58.ctor1 ]
  %v35.2 = phi i64 [ %t.95, %b0.i58.ctor0 ], [ 0, %b0.i58.ctor1 ]
  call fastcc void @f.show_deep(i1 noundef %v35.0, i1 noundef %v35.1, i64 noundef %v35.2)
  %t.101 = zext i1 false to i64
  store i64 %t.101, ptr %v1
  br i1 false, label %b0.i62.ctor1, label %b0.i62.ctor0
b0.i62.ctor0:
  %t.102 = zext i1 true to i64
  %t.103 = getelementptr i8, ptr %v1, i64 8
  store i64 %t.102, ptr %t.103
  %t.104 = getelementptr i8, ptr %v1, i64 16
  store i64 0, ptr %t.104
  br label %b0.i62.join
b0.i62.ctor1:
  br label %b0.i62.join
b0.i62.join:
  %t.105 = load i64, ptr %v1
  %t.106 = freeze i64 %t.105
  %v38.0 = trunc i64 %t.106 to i1
  br i1 %v38.0, label %b0.i63.ctor1, label %b0.i63.ctor0
b0.i63.ctor0:
  %t.109 = getelementptr i8, ptr %v1, i64 8
  %t.110 = load i64, ptr %t.109
  %t.111 = freeze i64 %t.110
  %t.107 = trunc i64 %t.111 to i1
  %t.112 = getelementptr i8, ptr %v1, i64 16
  %t.113 = load i64, ptr %t.112
  %t.108 = freeze i64 %t.113
  br label %b0.i63.join
b0.i63.ctor1:
  br label %b0.i63.join
b0.i63.join:
  %v38.1 = phi i1 [ %t.107, %b0.i63.ctor0 ], [ false, %b0.i63.ctor1 ]
  %v38.2 = phi i64 [ %t.108, %b0.i63.ctor0 ], [ 0, %b0.i63.ctor1 ]
  call fastcc void @f.show_deep(i1 noundef %v38.0, i1 noundef %v38.1, i64 noundef %v38.2)
  %t.114 = zext i1 true to i64
  store i64 %t.114, ptr %v1
  br i1 true, label %b0.i66.ctor1, label %b0.i66.ctor0
b0.i66.ctor0:
  %t.115 = zext i1 false to i64
  %t.116 = getelementptr i8, ptr %v1, i64 8
  store i64 %t.115, ptr %t.116
  %t.117 = getelementptr i8, ptr %v1, i64 16
  store i64 0, ptr %t.117
  br label %b0.i66.join
b0.i66.ctor1:
  br label %b0.i66.join
b0.i66.join:
  %t.118 = load i64, ptr %v1
  %t.119 = freeze i64 %t.118
  %v40.0 = trunc i64 %t.119 to i1
  br i1 %v40.0, label %b0.i67.ctor1, label %b0.i67.ctor0
b0.i67.ctor0:
  %t.122 = getelementptr i8, ptr %v1, i64 8
  %t.123 = load i64, ptr %t.122
  %t.124 = freeze i64 %t.123
  %t.120 = trunc i64 %t.124 to i1
  %t.125 = getelementptr i8, ptr %v1, i64 16
  %t.126 = load i64, ptr %t.125
  %t.121 = freeze i64 %t.126
  br label %b0.i67.join
b0.i67.ctor1:
  br label %b0.i67.join
b0.i67.join:
  %v40.1 = phi i1 [ %t.120, %b0.i67.ctor0 ], [ false, %b0.i67.ctor1 ]
  %v40.2 = phi i64 [ %t.121, %b0.i67.ctor0 ], [ 0, %b0.i67.ctor1 ]
  call fastcc void @f.show_deep(i1 noundef %v40.0, i1 noundef %v40.1, i64 noundef %v40.2)
  call void @free(ptr noundef %v1)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
