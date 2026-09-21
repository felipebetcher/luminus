; the LLVM IR of a Luminus program (m5.md B2)
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"none\00"
@s.1 = private constant [11 x i8] c"outer none\00"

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

; function show_nested
define internal fastcc void @f.show_nested(i1 noundef %v0.0, i1 noundef %v0.1, i64 noundef %v0.2) nounwind {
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
  %t.0 = call i32 @puts(ptr noundef @s.1)
  %t.1 = freeze i32 %t.0
  %v3 = sext i32 %t.1 to i64
  ret void
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  call fastcc void @f.show_nested(i1 noundef false, i1 noundef false, i64 noundef 7)
  call fastcc void @f.show_nested(i1 noundef false, i1 noundef true, i64 noundef 0)
  call fastcc void @f.show_nested(i1 noundef true, i1 noundef false, i64 noundef 0)
  %t.0 = call ptr @malloc(i64 noundef 24)
  %v7 = freeze ptr %t.0
  %v8 = getelementptr inbounds i8, ptr %v7, i64 0
  store i64 5, ptr %v8
  %v10 = getelementptr inbounds i8, ptr %v7, i64 8
  %t.1 = zext i1 false to i64
  store i64 %t.1, ptr %v10
  br i1 false, label %b0.i15.ctor1, label %b0.i15.ctor0
b0.i15.ctor0:
  %t.2 = getelementptr i8, ptr %v10, i64 8
  store i64 7, ptr %t.2
  br label %b0.i15.join
b0.i15.ctor1:
  br label %b0.i15.join
b0.i15.join:
  %v11 = load i64, ptr %v8
  call fastcc void @f.print_line(i64 noundef %v11)
  %t.3 = load i64, ptr %v10
  %v12.0 = trunc i64 %t.3 to i1
  br i1 %v12.0, label %b0.i18.ctor1, label %b0.i18.ctor0
b0.i18.ctor0:
  %t.5 = getelementptr i8, ptr %v10, i64 8
  %t.4 = load i64, ptr %t.5
  br label %b0.i18.join
b0.i18.ctor1:
  br label %b0.i18.join
b0.i18.join:
  %v12.1 = phi i64 [ %t.4, %b0.i18.ctor0 ], [ 0, %b0.i18.ctor1 ]
  call fastcc void @f.show_option(i1 noundef %v12.0, i64 noundef %v12.1)
  call void @free(ptr noundef %v7)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
