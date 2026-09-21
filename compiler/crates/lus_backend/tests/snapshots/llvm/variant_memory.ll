; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

@s.0 = private constant [11 x i8] c"an address\00"
@s.1 = private constant [4 x i8] c"dot\00"
@s.2 = private constant [4 x i8] c"box\00"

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

; function show
define internal fastcc void @f.show(i1 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2) nounwind {
b0:
  br i1 %v0.0, label %b0.arm1, label %b0.arm0
b0.arm0:
  br label %b1
b0.arm1:
  br label %b2
b1:
  %v1 = phi i64 [ %v0.1, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v1)
  ret void
b2:
  %v2 = phi ptr [ %v0.2, %b0.arm1 ]
  %t.0 = call i32 @puts(ptr noundef @s.0)
  %t.1 = freeze i32 %t.0
  %v4 = sext i32 %t.1 to i64
  ret void
}

; function show_shape
define internal fastcc void @f.show_shape(i64 noundef %v0.0, i64 noundef %v0.1, ptr noundef %v0.2) nounwind {
b0:
  switch i64 %v0.0, label %b0.missing [
    i64 0, label %b1
    i64 1, label %b0.arm1
    i64 2, label %b0.arm2
  ]
b0.arm1:
  br label %b2
b0.arm2:
  br label %b3
b0.missing:
  unreachable
b1:
  %t.0 = call i32 @puts(ptr noundef @s.1)
  %t.1 = freeze i32 %t.0
  %v2 = sext i32 %t.1 to i64
  ret void
b2:
  %v3 = phi i64 [ %v0.1, %b0.arm1 ]
  call fastcc void @f.print_line(i64 noundef %v3)
  ret void
b3:
  %v4 = phi i64 [ %v0.1, %b0.arm2 ]
  %v5 = phi ptr [ %v0.2, %b0.arm2 ]
  %t.2 = call i32 @puts(ptr noundef @s.2)
  %t.3 = freeze i32 %t.2
  %v7 = sext i32 %t.3 to i64
  call fastcc void @f.print_line(i64 noundef %v4)
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call ptr @malloc(i64 noundef 24)
  %v1 = freeze ptr %t.0
  %v2 = getelementptr inbounds i8, ptr %v1, i64 0
  store i64 3, ptr %v2
  %v4 = getelementptr inbounds i8, ptr %v1, i64 8
  %t.1 = zext i1 false to i64
  store i64 %t.1, ptr %v4
  br i1 false, label %b0.i8.ctor1, label %b0.i8.ctor0
b0.i8.ctor0:
  %t.2 = getelementptr i8, ptr %v4, i64 8
  store i64 42, ptr %t.2
  br label %b0.i8.join
b0.i8.ctor1:
  %t.3 = getelementptr i8, ptr %v4, i64 8
  store ptr null, ptr %t.3
  br label %b0.i8.join
b0.i8.join:
  %v7 = load i64, ptr %v2
  call fastcc void @f.print_line(i64 noundef %v7)
  %t.4 = load i64, ptr %v4
  %v8.0 = trunc i64 %t.4 to i1
  br i1 %v8.0, label %b0.i11.ctor1, label %b0.i11.ctor0
b0.i11.ctor0:
  %t.6 = getelementptr i8, ptr %v4, i64 8
  %t.5 = load i64, ptr %t.6
  br label %b0.i11.join
b0.i11.ctor1:
  %t.8 = getelementptr i8, ptr %v4, i64 8
  %t.7 = load ptr, ptr %t.8
  br label %b0.i11.join
b0.i11.join:
  %v8.1 = phi i64 [ %t.5, %b0.i11.ctor0 ], [ 0, %b0.i11.ctor1 ]
  %v8.2 = phi ptr [ null, %b0.i11.ctor0 ], [ %t.7, %b0.i11.ctor1 ]
  call fastcc void @f.show(i1 noundef %v8.0, i64 noundef %v8.1, ptr noundef %v8.2)
  %t.9 = zext i1 true to i64
  store i64 %t.9, ptr %v4
  br i1 true, label %b0.i14.ctor1, label %b0.i14.ctor0
b0.i14.ctor0:
  %t.10 = getelementptr i8, ptr %v4, i64 8
  store i64 0, ptr %t.10
  br label %b0.i14.join
b0.i14.ctor1:
  %t.11 = getelementptr i8, ptr %v4, i64 8
  store ptr %v1, ptr %t.11
  br label %b0.i14.join
b0.i14.join:
  %t.12 = load i64, ptr %v4
  %v10.0 = trunc i64 %t.12 to i1
  br i1 %v10.0, label %b0.i15.ctor1, label %b0.i15.ctor0
b0.i15.ctor0:
  %t.14 = getelementptr i8, ptr %v4, i64 8
  %t.13 = load i64, ptr %t.14
  br label %b0.i15.join
b0.i15.ctor1:
  %t.16 = getelementptr i8, ptr %v4, i64 8
  %t.15 = load ptr, ptr %t.16
  br label %b0.i15.join
b0.i15.join:
  %v10.1 = phi i64 [ %t.13, %b0.i15.ctor0 ], [ 0, %b0.i15.ctor1 ]
  %v10.2 = phi ptr [ null, %b0.i15.ctor0 ], [ %t.15, %b0.i15.ctor1 ]
  call fastcc void @f.show(i1 noundef %v10.0, i64 noundef %v10.1, ptr noundef %v10.2)
  call void @free(ptr noundef %v1)
  %v13 = mul nuw i64 3, 16
  %t.17 = call ptr @malloc(i64 noundef %v13)
  %v14 = freeze ptr %t.17
  %v16 = getelementptr inbounds [16 x i8], ptr %v14, i64 0
  %t.18 = zext i1 false to i64
  store i64 %t.18, ptr %v16
  br i1 false, label %b0.i26.ctor1, label %b0.i26.ctor0
b0.i26.ctor0:
  %t.19 = getelementptr i8, ptr %v16, i64 8
  store i64 100, ptr %t.19
  br label %b0.i26.join
b0.i26.ctor1:
  %t.20 = getelementptr i8, ptr %v16, i64 8
  store ptr null, ptr %t.20
  br label %b0.i26.join
b0.i26.join:
  %v20 = getelementptr inbounds [16 x i8], ptr %v14, i64 1
  %t.21 = zext i1 true to i64
  store i64 %t.21, ptr %v20
  br i1 true, label %b0.i30.ctor1, label %b0.i30.ctor0
b0.i30.ctor0:
  %t.22 = getelementptr i8, ptr %v20, i64 8
  store i64 0, ptr %t.22
  br label %b0.i30.join
b0.i30.ctor1:
  %t.23 = getelementptr i8, ptr %v20, i64 8
  store ptr %v14, ptr %t.23
  br label %b0.i30.join
b0.i30.join:
  %v23 = getelementptr inbounds [16 x i8], ptr %v14, i64 2
  %t.24 = zext i1 false to i64
  store i64 %t.24, ptr %v23
  br i1 false, label %b0.i35.ctor1, label %b0.i35.ctor0
b0.i35.ctor0:
  %t.25 = getelementptr i8, ptr %v23, i64 8
  store i64 7, ptr %t.25
  br label %b0.i35.join
b0.i35.ctor1:
  %t.26 = getelementptr i8, ptr %v23, i64 8
  store ptr null, ptr %t.26
  br label %b0.i35.join
b0.i35.join:
  br label %b1
b1:
  %v27 = phi i64 [ 0, %b0.i35.join ], [ %v32, %b2.i1.join ]
  %v28 = icmp uge i64 %v27, 3
  br i1 %v28, label %b3, label %b2
b2:
  %v29 = getelementptr inbounds [16 x i8], ptr %v14, i64 %v27
  %t.27 = load i64, ptr %v29
  %v30.0 = trunc i64 %t.27 to i1
  br i1 %v30.0, label %b2.i1.ctor1, label %b2.i1.ctor0
b2.i1.ctor0:
  %t.29 = getelementptr i8, ptr %v29, i64 8
  %t.28 = load i64, ptr %t.29
  br label %b2.i1.join
b2.i1.ctor1:
  %t.31 = getelementptr i8, ptr %v29, i64 8
  %t.30 = load ptr, ptr %t.31
  br label %b2.i1.join
b2.i1.join:
  %v30.1 = phi i64 [ %t.28, %b2.i1.ctor0 ], [ 0, %b2.i1.ctor1 ]
  %v30.2 = phi ptr [ null, %b2.i1.ctor0 ], [ %t.30, %b2.i1.ctor1 ]
  call fastcc void @f.show(i1 noundef %v30.0, i64 noundef %v30.1, ptr noundef %v30.2)
  %v32 = add nuw i64 %v27, 1
  br label %b1
b3:
  call void @free(ptr noundef %v14)
  %v34 = mul nuw i64 3, 24
  %t.32 = call ptr @malloc(i64 noundef %v34)
  %v35 = freeze ptr %t.32
  %v37 = getelementptr inbounds [24 x i8], ptr %v35, i64 0
  store i64 0, ptr %v37
  switch i64 0, label %b3.i7.ctor0 [
    i64 1, label %b3.i7.ctor1
    i64 2, label %b3.i7.ctor2
  ]
b3.i7.ctor0:
  br label %b3.i7.join
b3.i7.ctor1:
  %t.33 = getelementptr i8, ptr %v37, i64 8
  store i64 0, ptr %t.33
  br label %b3.i7.join
b3.i7.ctor2:
  %t.34 = getelementptr i8, ptr %v37, i64 8
  store i64 0, ptr %t.34
  %t.35 = getelementptr i8, ptr %v37, i64 16
  store ptr null, ptr %t.35
  br label %b3.i7.join
b3.i7.join:
  %v40 = getelementptr inbounds [24 x i8], ptr %v35, i64 1
  store i64 1, ptr %v40
  switch i64 1, label %b3.i12.ctor0 [
    i64 1, label %b3.i12.ctor1
    i64 2, label %b3.i12.ctor2
  ]
b3.i12.ctor0:
  br label %b3.i12.join
b3.i12.ctor1:
  %t.36 = getelementptr i8, ptr %v40, i64 8
  store i64 8, ptr %t.36
  br label %b3.i12.join
b3.i12.ctor2:
  %t.37 = getelementptr i8, ptr %v40, i64 8
  store i64 8, ptr %t.37
  %t.38 = getelementptr i8, ptr %v40, i64 16
  store ptr null, ptr %t.38
  br label %b3.i12.join
b3.i12.join:
  %v44 = getelementptr inbounds [24 x i8], ptr %v35, i64 2
  store i64 2, ptr %v44
  switch i64 2, label %b3.i17.ctor0 [
    i64 1, label %b3.i17.ctor1
    i64 2, label %b3.i17.ctor2
  ]
b3.i17.ctor0:
  br label %b3.i17.join
b3.i17.ctor1:
  %t.39 = getelementptr i8, ptr %v44, i64 8
  store i64 9, ptr %t.39
  br label %b3.i17.join
b3.i17.ctor2:
  %t.40 = getelementptr i8, ptr %v44, i64 8
  store i64 9, ptr %t.40
  %t.41 = getelementptr i8, ptr %v44, i64 16
  store ptr %v35, ptr %t.41
  br label %b3.i17.join
b3.i17.join:
  br label %b4
b4:
  %v47 = phi i64 [ 0, %b3.i17.join ], [ %v52, %b5.i1.join ]
  %v48 = icmp uge i64 %v47, 3
  br i1 %v48, label %b6, label %b5
b5:
  %v49 = getelementptr inbounds [24 x i8], ptr %v35, i64 %v47
  %v50.0 = load i64, ptr %v49
  switch i64 %v50.0, label %b5.i1.ctor0 [
    i64 1, label %b5.i1.ctor1
    i64 2, label %b5.i1.ctor2
  ]
b5.i1.ctor0:
  br label %b5.i1.join
b5.i1.ctor1:
  %t.43 = getelementptr i8, ptr %v49, i64 8
  %t.42 = load i64, ptr %t.43
  br label %b5.i1.join
b5.i1.ctor2:
  %t.45 = getelementptr i8, ptr %v49, i64 8
  %t.44 = load i64, ptr %t.45
  %t.47 = getelementptr i8, ptr %v49, i64 16
  %t.46 = load ptr, ptr %t.47
  br label %b5.i1.join
b5.i1.join:
  %v50.1 = phi i64 [ 0, %b5.i1.ctor0 ], [ %t.42, %b5.i1.ctor1 ], [ %t.44, %b5.i1.ctor2 ]
  %v50.2 = phi ptr [ null, %b5.i1.ctor0 ], [ null, %b5.i1.ctor1 ], [ %t.46, %b5.i1.ctor2 ]
  call fastcc void @f.show_shape(i64 noundef %v50.0, i64 noundef %v50.1, ptr noundef %v50.2)
  %v52 = add nuw i64 %v47, 1
  br label %b4
b6:
  call void @free(ptr noundef %v35)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
