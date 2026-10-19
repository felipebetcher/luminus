; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

@s.0 = private constant [5 x i8] c"none\00"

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

; function search
define internal fastcc noundef { i64, i64 } @f.search(ptr noundef noalias readonly %v0, i64 noundef %v1, i64 noundef %v2) mustprogress willreturn nounwind {
b0:
  br label %b1
b1:
  %v4 = phi i64 [ 0, %b0 ], [ %v4, %b6 ], [ %v18, %b7 ]
  %v5 = phi i64 [ %v2, %b0 ], [ %v10, %b6 ], [ %v5, %b7 ]
  %v6 = icmp uge i64 %v4, %v5
  br i1 %v6, label %b3, label %b2
b2:
  %v7 = sub nuw i64 %v5, %v4
  %v9 = lshr i64 %v7, 1
  %v10 = add nuw i64 %v4, %v9
  %v11 = getelementptr inbounds [8 x i8], ptr %v0, i64 %v10
  %v12 = load i64, ptr %v11, align 8
  %v13 = icmp ne i64 %v12, %v1
  br i1 %v13, label %b5, label %b4
b3:
  %t.0 = insertvalue { i64, i64 } poison, i64 1, 0
  %t.1 = insertvalue { i64, i64 } %t.0, i64 0, 1
  ret { i64, i64 } %t.1
b4:
  %t.2 = insertvalue { i64, i64 } poison, i64 0, 0
  %t.3 = insertvalue { i64, i64 } %t.2, i64 %v10, 1
  ret { i64, i64 } %t.3
b5:
  %v16 = icmp uge i64 %v1, %v12
  br i1 %v16, label %b7, label %b6
b6:
  br label %b1
b7:
  %v18 = add nuw i64 %v10, 1
  br label %b1
}

; function report
define internal fastcc void @f.report(i64 noundef %v0.0, i64 noundef %v0.1) nounwind {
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

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %v2 = mul nuw i64 10, 8
  %t.0 = call ptr @malloc(i64 noundef %v2)
  %v3 = freeze ptr %t.0
  br label %b1
b1:
  %v6 = phi i64 [ 0, %b0 ], [ %v11, %b2 ]
  %v7 = phi i64 [ 3, %b0 ], [ %v13, %b2 ]
  %v8 = icmp uge i64 %v6, 10
  br i1 %v8, label %b3, label %b2
b2:
  %v9 = getelementptr inbounds [8 x i8], ptr %v3, i64 %v6
  store i64 %v7, ptr %v9, align 8
  %v11 = add nuw i64 %v6, 1
  %v13 = add nuw i64 %v7, 7
  br label %b1
b3:
  %t.1 = call fastcc noundef { i64, i64 } @f.search(ptr noundef %v3, i64 noundef 45, i64 noundef 10)
  %v15.0 = extractvalue { i64, i64 } %t.1, 0
  %v15.1 = extractvalue { i64, i64 } %t.1, 1
  call fastcc void @f.report(i64 noundef %v15.0, i64 noundef %v15.1)
  %t.2 = call fastcc noundef { i64, i64 } @f.search(ptr noundef %v3, i64 noundef 50, i64 noundef 10)
  %v17.0 = extractvalue { i64, i64 } %t.2, 0
  %v17.1 = extractvalue { i64, i64 } %t.2, 1
  call fastcc void @f.report(i64 noundef %v17.0, i64 noundef %v17.1)
  %t.3 = call fastcc noundef { i64, i64 } @f.search(ptr noundef %v3, i64 noundef 3, i64 noundef 10)
  %v19.0 = extractvalue { i64, i64 } %t.3, 0
  %v19.1 = extractvalue { i64, i64 } %t.3, 1
  call fastcc void @f.report(i64 noundef %v19.0, i64 noundef %v19.1)
  %t.4 = call fastcc noundef { i64, i64 } @f.search(ptr noundef %v3, i64 noundef 66, i64 noundef 10)
  %v21.0 = extractvalue { i64, i64 } %t.4, 0
  %v21.1 = extractvalue { i64, i64 } %t.4, 1
  call fastcc void @f.report(i64 noundef %v21.0, i64 noundef %v21.1)
  call void @free(ptr noundef %v3)
  ret void
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
