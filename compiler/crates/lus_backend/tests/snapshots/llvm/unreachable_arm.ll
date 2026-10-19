; the LLVM IR of a Luminus program
target triple = "arm64-apple-macosx"

declare i32 @putchar(i32 noundef)
declare void @exit(i32 noundef)

declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)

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

; function start
define internal fastcc void @f.start() nounwind {
b0:
  %t.1 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 3, i64 4)
  %v2.1 = extractvalue { i64, i1 } %t.1, 0
  %t.0 = extractvalue { i64, i1 } %t.1, 1
  %v2.0 = zext i1 %t.0 to i64
  switch i64 %v2.0, label %b0.missing [
    i64 0, label %b0.arm0
  ]
b0.arm0:
  br label %b1
b0.missing:
  unreachable
b1:
  %v3 = phi i64 [ %v2.1, %b0.arm0 ]
  call fastcc void @f.print_line(i64 noundef %v3)
  %t.2 = trunc i64 3 to i32
  call void @exit(i32 noundef %t.2)
  unreachable
}

; the entry point of C
define noundef i32 @main() nounwind {
b0:
  call fastcc void @f.start()
  ret i32 0
}
