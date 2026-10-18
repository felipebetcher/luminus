; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [14 x i8] c"out of memory\00"

declare ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare i32 @puts(ptr noundef)
declare void @exit(i32 noundef)
declare i32 @putchar(i32 noundef)

declare void @llvm.trap()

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
  %v8 = sub i64 %v2, 10
  %v10 = add i64 %v3, 1
  br label %b1
b4:
  %v12 = add i64 %v2, 48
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

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v2 = mul i64 1000, 8
  %t.0 = call ptr @malloc(i64 noundef %v2)
  %v3 = freeze ptr %t.0
  %v5 = icmp ne ptr %v3, null
  br i1 %v5, label %b2, label %b1
b1:
  %t.1 = call i32 @puts(ptr noundef @s.0)
  %t.2 = freeze i32 %t.1
  %v7 = sext i32 %t.2 to i64
  %t.3 = trunc i64 1 to i32
  call void @exit(i32 noundef %t.3)
  call void @llvm.trap()
  unreachable
b2:
  br label %b3
b3:
  %v10 = phi i64 [ 0, %b2 ], [ %v14, %b4 ]
  %v11 = icmp uge i64 %v10, 1000
  br i1 %v11, label %b5, label %b4
b4:
  %v12 = getelementptr [8 x i8], ptr %v3, i64 %v10
  store i64 %v10, ptr %v12, align 8
  %v14 = add i64 %v10, 1
  br label %b3
b5:
  br label %b6
b6:
  %v17 = phi i64 [ 0, %b5 ], [ %v24, %b7 ]
  %v18 = phi i64 [ 0, %b5 ], [ %v22, %b7 ]
  %v19 = icmp uge i64 %v17, 1000
  br i1 %v19, label %b8, label %b7
b7:
  %v20 = getelementptr [8 x i8], ptr %v3, i64 %v17
  %v21 = load i64, ptr %v20, align 8
  %v22 = add i64 %v18, %v21
  %v24 = add i64 %v17, 1
  br label %b6
b8:
  call fastcc void @f.print_line(i64 noundef %v18)
  call void @free(ptr noundef %v3)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
