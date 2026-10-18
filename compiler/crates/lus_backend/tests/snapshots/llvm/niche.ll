; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i32 @putchar(i32 noundef)
declare void @exit(i32 noundef)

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

; function read_or
define internal fastcc noundef i64 @f.read_or(ptr noundef %v0, i64 noundef %v1) nounwind {
b0:
  %t.0 = icmp eq ptr %v0, null
  br i1 %t.0, label %b2, label %b0.arm0
b0.arm0:
  br label %b1
b1:
  %v2 = phi ptr [ %v0, %b0.arm0 ]
  %v3 = load i64, ptr %v2, align 8
  ret i64 %v3
b2:
  ret i64 %v1
}

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.0 = call ptr @malloc(i64 noundef 16)
  %v1 = freeze ptr %t.0
  %v3 = icmp ne ptr %v1, null
  br i1 %v3, label %b2, label %b1
b1:
  %t.1 = trunc i64 1 to i32
  call void @exit(i32 noundef %t.1)
  unreachable
b2:
  store i64 42, ptr %v1, align 8
  %v8 = call fastcc noundef i64 @f.read_or(ptr noundef %v1, i64 noundef 7)
  call fastcc void @f.print_line(i64 noundef %v8)
  %v10 = call fastcc noundef i64 @f.read_or(ptr noundef null, i64 noundef 7)
  call fastcc void @f.print_line(i64 noundef %v10)
  %v11 = getelementptr inbounds i8, ptr %v1, i64 8
  store ptr %v1, ptr %v11, align 8
  %v12 = load ptr, ptr %v11, align 8
  %v13 = call fastcc noundef i64 @f.read_or(ptr noundef %v12, i64 noundef 7)
  call fastcc void @f.print_line(i64 noundef %v13)
  store ptr null, ptr %v11, align 8
  %v14 = load ptr, ptr %v11, align 8
  %v15 = call fastcc noundef i64 @f.read_or(ptr noundef %v14, i64 noundef 7)
  call fastcc void @f.print_line(i64 noundef %v15)
  call fastcc void @f.print_line(i64 noundef 8)
  call fastcc void @f.print_line(i64 noundef 16)
  call void @free(ptr noundef %v1)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
